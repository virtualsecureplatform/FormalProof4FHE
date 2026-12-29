module
public import FormalProof4FHE.HasteBoots.HayateSequential

@[expose] public section
/-!
# Generating the two replay schedules from native request positions

The address space can contain the framed transcript, receipts and
other hash inputs. The sender gets an oracle for auxiliary inputs,
the adversary's output, and the earlier response tapes. The key
sender additionally gets the entire main history. There is no
separate causality or oracle-independence hypothesis on these senders.
Each returned input must encode the slot requested by the verifier.
-/
namespace FormalProof4FHE.HasteBoots.HayateDispatch

open HayateProfiles (Tape)
open InputIndexedOracle (Input)
open TranscriptFrame (Frame decodeAll littleEndian)
open HayateAddress (Leaf)
open HayateOrder (Transcript)
open HayateIndex (Layout Located)
open HayateChildren (effective index Link)
open HayateFiatShamir (refresh)
open Quantum
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

variable {D : Type} {W : QReg → Type} {ms ks bs : List Bool}

def active (input : Input) :=
  ∃ xs a, decodeAll input = some (xs ++ [a]) ∧ effective a = true

def seed (n : ℕ) (input : Input) :=
  ∃ xs, decodeAll input = some (xs ++ [⟨2,HayateSeeds.label,littleEndian 8 64⟩]) ∧
    (HayateSeeds.responses xs).length = n

variable (bytes : D → Input)

def side (f : D → Tape) (z : D) := if active (bytes z) then 0 else f z

def fits {n : ℕ} (a : Layout n) (i : Fin n) (z : D) :=
  active (bytes z) ∧ index (bytes z) = a.position i

def tag {n : ℕ} (a : Layout n) (z : D) : Option (Fin n) :=
  if h : ∃ i, fits bytes a i z then some h.choose else none

theorem assigned {n : ℕ} (a : Layout n) (z : D) (i : Fin n) :
    tag bytes a z = some i ↔ fits bytes a i z := by
  constructor
  · unfold tag
    split
    · next h =>
      intro eq
      rw [← Option.some.inj eq]
      exact h.choose_spec
    · simp
  intro hit
  have h : ∃ j, fits bytes a j z := ⟨i,hit⟩
  rw [tag,dite_eq_left h]
  exact congrArg some (a.injective (h.choose_spec.2.symm.trans hit.2))

theorem stable {n : ℕ} (a : Layout n) (i : Fin n) (f g : D → Tape)
    (agree : ∀ z, tag bytes a z ≠ some i → f z = g z) : side bytes f = side bytes g := by
  funext z
  by_cases h : active (bytes z)
  · simp [side,h]
  simp [side,h,agree z (fun eq => h ((assigned bytes a z i).mp eq).1)]

abbrev Select (n : ℕ) (W : QReg → Type) :=
  (D → Tape) → Leaf W → {z : D // seed n (bytes z)}

def later (n old : ℕ) (choose : Select bytes n W) : HayateSeeds.Draw D W :=
  let domain := fun z => seed n (bytes z)
  HayateChildren.draw bytes old domain
    (fun f l => (choose (refresh domain f (fun _ => 0)) l).val)
    (fun _ _ => Subtype.property _)
    (by
      intro f g agree
      have eq : refresh domain f (fun _ => 0) = refresh domain g (fun _ => 0) := by
        funext z
        by_cases hz : domain z
        · simp [refresh,hz]
        simp [refresh,hz,agree z hz]
      rw [eq])

structure Plan (D : Type) (W : QReg → Type) (ms ks : List Bool) where
  encode : D → Input
  a : Layout ms.length
  b : Layout ks.length
  after : a.offset+a.early+a.late ≤ b.offset
  main : ∀ i, (D → Tape) → Leaf W → List Tape → {z : D // fits encode a i z}
  key : ∀ i, (D → Tape) → Leaf W → List Tape → List Tape → {z : D // fits encode b i z}
  gkr : Select encode 2 W
  pcs : Select encode 3 W

namespace Plan
variable (p : Plan D W ms ks)

def first : Transcript D W ms where
  tag := tag p.encode p.a
  request := fun i f l xs => (p.main i (side p.encode f) l xs).val
  tagged := fun i _ _ _ => (assigned p.encode p.a _ i).mpr (Subtype.property _)

def second : Transcript D W ks where
  tag := tag p.encode p.b
  request := fun i f l xs =>
    (p.key i (side p.encode f) l (p.first.history f l ms.length) xs).val
  tagged := fun i _ _ _ => (assigned p.encode p.b _ i).mpr (Subtype.property _)

theorem prior : p.first.prior := by
  intro i j _ f g same
  funext l xs
  simp only [first]
  rw [stable p.encode p.a j f g same]

theorem follows : HayatePaths.Follows p.first p.second where
  earlier := by
    intro i f g same j
    funext l xs
    simp only [first]
    rw [stable p.encode p.b i f g same]
  later := by
    intro i f g l same prev j _
    funext xs
    simp only [second]
    rw [stable p.encode p.b i f g same,prev]

def link : Link p.first p.second where
  bytes := p.encode
  a := p.a
  b := p.b
  main := ⟨fun i z h => ((assigned p.encode p.a z i).mp h).2⟩
  key := ⟨fun i z h => ((assigned p.encode p.b z i).mp h).2⟩
  after := p.after
  follows := p.follows
  gkr := later p.encode 2 0 p.gkr
  pcs := later p.encode 3 1 p.pcs

theorem causal : p.first.schedule.causal := p.first.causal p.prior

end Plan

end
end FormalProof4FHE.HasteBoots.HayateDispatch
