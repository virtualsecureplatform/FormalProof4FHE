module
public import FormalProof4FHE.HasteBoots.HayateOverlap
public import FormalProof4FHE.HasteBoots.HayateWire

@[expose] public section
/-!
# Reuse of a child seed on the same parent path

A child seed request returns the first 64 bytes. The parent has
already absorbed the earlier seed as a kind-3 frame. Reading that
frame from the later request gives a fixed target, including when
the adversary has chosen the whole submitted proof adaptively. This
is a statement about two specified positions on one recorded path.
-/
namespace FormalProof4FHE.HasteBoots.HayateSeeds

open InputIndexedOracle (Input Byte)
open TranscriptFrame (Frame Valid encodeMany decodeAll)
open NativeTranscript (utf8)
open WhirNoPowQueries (RawNoPow)
open HayateProfiles (Tape)
open HayateAddress (Leaf)
open HayateSecurity (Event)
open HayateTape (fraction)
open HayateQuantumFold (firstBytes prefix_law)
open HayateFiatShamir (success conditioned rate)
open HayateReplay (scaled split_success)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024

abbrev Seed := RawNoPow 8

def take (raw : Tape) : Seed := firstBytes (by decide) raw

theorem singleton {A : Type} [Fintype A] (s : A) :
    fraction (fun x => x = s) ≤ 1/(Fintype.card A : ℝ) := by
  unfold fraction rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_one (R := ℝ)]
  exact Nat.cast_le.mpr (HayateStops.single s)

theorem chance (s : Seed) : fraction (fun raw : Tape => take raw = s) ≤ 1/(2:ℝ)^512 := by
  rw [show (fun raw : Tape => take raw = s) =
      (fun raw : Tape => (fun x => x = s) (firstBytes (by decide : 8 ≤ 576) raw)) from rfl,
    prefix_law (by decide : 8 ≤ 576) (fun x => x = s)]
  have h : Fintype.card Seed = 2^512 := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    decide
  refine (singleton s).trans ?_
  rw [h,Nat.cast_pow,Nat.cast_ofNat]

def label := utf8 "classical child seed"

def response (s : Seed) : Frame := ⟨3,label,List.ofFn s⟩

def responses (xs : List Frame) : List Frame :=
  xs.filter (fun x => x.kind == 3 && x.label == label)

def read (pos : ℕ) (x : Input) : Seed :=
  let previous := ((responses ((decodeAll x).getD []))[pos]?).map Frame.message
  fun i => ((previous.getD [])[i.val]?).getD 0

theorem recorded {xs ys : List Frame} (s : Seed)
    (valid : ∀ a ∈ xs ++ response s :: ys, Valid a) :
    read (responses xs).length (encodeMany (xs ++ response s :: ys)) = s := by
  funext i
  rw [read,TranscriptFrame.decodeAll_encodeMany _ valid]
  simp only [Option.getD_some,responses,List.filter_append,List.filter_cons,response,
    beq_self_eq_true,Bool.and_self,↓reduceIte,List.getElem?_append_right le_rfl,
    Nat.sub_self,List.getElem?_cons_zero,Option.map_some]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  rfl

variable {D : Type} {W : QReg → Type}

structure Draw (D : Type) (W : QReg → Type) where
  domain : D → Prop
  pick : (D → Tape) → Leaf W → D
  inside : ∀ f l, domain (pick f l)
  causal : ∀ f g, (∀ z, ¬ domain z → f z = g z) → pick f = pick g
  earlier : D → Seed

namespace Draw
variable (a : Draw D W)

def repeated : Event D W := fun f l => take (f (a.pick f l)) = a.earlier (a.pick f l)

theorem includes (f : D → Tape) (l : Leaf W) (z : D)
    (seen : a.earlier (a.pick f l) = take (f z))
    (same : take (f (a.pick f l)) = take (f z)) : a.repeated f l :=
  same.trans seen.symm

end Draw

variable [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)
include hq hQ qt qt'

theorem one (a : Draw D W) :
    success I adv ρ a.repeated ≤ ENNReal.ofReal (1/(2:ℝ)^381) :=
  (conditioned I adv ρ hq hQ a.domain (fun _ x y => take y = a.earlier x) a.pick
    a.inside a.causal (fun _ _ _ => rfl)
    (by positivity) (by norm_num) (fun _ x => chance (a.earlier x))).trans (scaled qt qt' 381 le_rfl)

theorem two (lookup opening : Draw D W) :
    success I adv ρ (fun f l => lookup.repeated f l ∨ opening.repeated f l) ≤
      ENNReal.ofReal (1/(2:ℝ)^380) := by
  refine (split_success I adv ρ _ lookup.repeated opening.repeated (fun _ _ h => h)).trans
    ((add_le_add (one I adv ρ hq hQ qt qt' lookup) (one I adv ρ hq hQ qt qt' opening)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end
end FormalProof4FHE.HasteBoots.HayateSeeds
