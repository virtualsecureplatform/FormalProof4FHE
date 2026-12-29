module
public import FormalProof4FHE.HasteBoots.HayatePartial

@[expose] public section
/-!
# A local check at the actual verifier input

A fixed reader receives the input and an oracle with that slot masked
out. It may return the exceptional set of a verifier prefix or a larger
test with the same budget. Only inclusion at the actual reached prefixes
will be required. The short draw and reciprocal checks are derived from
the bytes independently of this reader.
-/
namespace FormalProof4FHE.HasteBoots.HayateReader

open InputIndexedOracle (Input)
open HayateChecks (Test)
open HayateVerifier (wide)
open HayateCosts (charge light)
open HayateProfiles (Tape)
open HayatePartial (stopped)
open HayateOrder (Transcript)
open HayateAddress (Leaf)
open HayateScript (Script)
open HayateFiatShamir (success covered conditioned rate)
open HayateOverlap (cap amp)
open HayateHalting (Fits)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024

variable {D A : Type} {bs : List Bool} {W : QReg → Type}

/-- One decoder is fixed across all outcomes of the adversary. -/
structure Reader (D : Type) (bs : List Bool) where
  read : Fin bs.length → (D → Tape) → Input → Test
  narrow : ∀ i, i ∉ wide bs → ∀ g z, light (read i g z).bad

/-- A decoder of the verifier and its preceding responses has the
    correct per-slot budget by construction. Failed decoding gives
    the empty set. -/
def replay (parse : ∀ i : Fin bs.length, (D → Tape) → Input →
    Option (Script A bs × (Fin i.val → Tape))) : Reader D bs where
  read i g z := match parse i g z with
    | none => .skip
    | some (v,xs) => v.current (List.ofFn xs)
  narrow := by
    intro i small g z
    split
    · change HayateTape.fraction (fun _ : Tape => False) ≤ 1 / (2:ℝ)^294
      simp only [HayateTape.fraction,rate,Finset.filter_false,Finset.card_empty,Nat.cast_zero,zero_div]
      positivity
    · apply Script.current_light
      rw [List.length_ofFn,List.getElem?_eq_getElem i.isLt]
      simp [wide] at small
      exact congrArg some small

def fee (bs : List Bool) (i : Fin bs.length) := 1 / (2:ℝ)^318 + charge (wide bs) i

theorem fees (i : Fin bs.length) : 0 ≤ fee bs i ∧ fee bs i < 1 := by
  unfold fee charge
  split <;> norm_num

theorem margin {q Q : ℕ} (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (fits : Fits bs) :
    ENNReal.ofReal (∑ i, fee bs i) * amp q Q ≤ cap := by
  refine le_trans ?_ (HayateOverlap.margin qt qt' fits)
  simp only [fee,Finset.sum_add_distrib]
  have nonneg : 0 ≤ ∑ i, charge (wide bs) i := by
    apply Finset.sum_nonneg
    intro i _
    unfold charge
    split <;> positivity
  rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun _ _ => by positivity)) nonneg,add_mul]
  exact add_le_add (HayateReplay.scaled qt qt' 169 (HayateInterrupt.total fits.1)) le_rfl

namespace Reader
variable (r : Reader D bs) (bytes : D → Input) (t : Transcript D W bs)
    (i : Fin bs.length) (f : D → Tape) (l : Leaf W)

def detector (z : D) (y : Tape) :=
  let g := t.schedule.frozen i f
  HayateStops.stop (HayatePartial.prior bytes g z) y ∨ (r.read i g (bytes z)).bad y

def hit :=
  r.detector bytes t i f (t.query i f l) (f (t.query i f l))

theorem stopped_hit (unique : Function.Injective bytes) (h : stopped bytes t i f l) :
    r.hit bytes t i f l := Or.inl (HayatePartial.atInput bytes t i f l unique h)

theorem stable (g : D → Tape) (same : ∀ z, ¬ t.schedule.domain i z → f z = g z) :
    r.detector bytes t i f = r.detector bytes t i g := by
  unfold detector
  rw [HayatePartial.frozen t i f g same]

theorem cost (z : D) : rate (r.detector bytes t i f) z ≤ fee bs i := by
  let g := t.schedule.frozen i f
  let prior := HayatePartial.prior bytes g z
  let test := r.read i g (bytes z)
  have up : rate (r.detector bytes t i f) z ≤
      HayateTape.fraction (HayateStops.stop prior) + HayateTape.fraction test.bad := by
    simp only [HayateTape.fraction,rate,← add_div]
    gcongr
    exact_mod_cast HayateSumcheck.either_le _ _ _ (fun _ h => h)
  refine up.trans (add_le_add (HayateStops.rate prior) ?_)
  unfold charge
  split
  · exact test.small.trans (le_add_of_nonneg_left (by positivity))
  · next small =>
    rw [add_zero]
    exact r.narrow i small g (bytes z)

/-- Only the path actually being charged needs a matching header
    at the indicated slot. -/
def mainLoss := ∃ j, r.hit bytes t j f l

def keyLoss := ∃ j, HayatePrior.supported (t.schedule.domain j) (t.query j) f l ∧
  r.hit bytes t j f l

variable [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (fits : Fits bs)
include hq hQ qt qt' fits

theorem main (causal : t.schedule.causal) :
    success I adv ρ (r.mainLoss bytes t) ≤ cap := by
  refine (covered I adv ρ _ (r.hit bytes t) (fun _ _ h => h)).trans
    (le_trans ?_ (margin qt qt' fits))
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (fees i).1),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact conditioned I adv ρ hq hQ _ (r.detector bytes t i) (t.query i)
    (t.schedule.inside i) (causal i) (r.stable bytes t i)
    (fees i).1 (fees i).2 (r.cost bytes t i)

theorem key :
    success I adv ρ (r.keyLoss bytes t) ≤ 4 * cap := by
  let event := fun j f l => HayatePrior.supported (t.schedule.domain j) (t.query j) f l ∧
    r.hit bytes t j f l
  refine (covered I adv ρ _ event (fun _ _ h => h)).trans
    (le_trans ?_ (mul_le_mul' le_rfl (margin qt qt' fits)))
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (fees i).1),Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact HayatePrior.find I adv ρ hq hQ _ (r.detector bytes t i) (t.query i) (event i)
    (fun f l h => ⟨t.schedule.inside i f l,h⟩) (r.stable bytes t i)
    (fees i).1 (fees i).2 (r.cost bytes t i)

end Reader
end
end FormalProof4FHE.HasteBoots.HayateReader
