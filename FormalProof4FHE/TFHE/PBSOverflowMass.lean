module
public import FormalProof4FHE.TFHE.PBSMixedActive
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
open scoped Classical
variable {X Y : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  [Fintype Y] [Nonempty Y] (ν : Measure X) [IsProbabilityMeasure ν]

/-- Excess over a cap on the mass of one state, in units of the
uniform probability. The selected input law may be a subprobability. -/
def excess (P : X → Prop) (f : X → Y) (a : ℝ) :=
  Profile.excess (Transport.mass ν P f) (fun _ => 1 / Fintype.card Y) a

omit [Nonempty Y] [IsProbabilityMeasure ν] [MeasurableSingletonClass X] [Countable X] in
theorem nonneg (P : X → Prop) (f : X → Y) (a : ℝ) : 0 ≤ excess ν P f a :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

omit [Nonempty Y] in
theorem portion (B : Y → Prop) :
    Profile.portion B (fun _ => 1 / Fintype.card Y) = 𝔼 y, flag (B y) := by
  simp only [Profile.portion,Fintype.expect_eq_sum_div_card,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : B y
  · rw [ite_eq_left h,flag_true h]
  rw [ite_eq_right h,flag_false h,zero_div]

omit [Nonempty Y] in
theorem iff_le (P : X → Prop) (f : X → Y) (a e : ℝ) :
    excess ν P f a ≤ e ↔
      ∀ B : Y → Prop, ν.real {x | P x ∧ B (f x)} ≤ a * (𝔼 y, flag (B y)) + e := by
  unfold excess
  rw [Profile.optimal]
  simp only [Profile.exactly,portion]

omit [Nonempty Y] in
theorem transfer (P : X → Prop) (f : X → Y) (a : ℝ) (B : Y → Prop) :
    ν.real {x | P x ∧ B (f x)} ≤ a * (𝔼 y, flag (B y)) + excess ν P f a :=
  (iff_le ν P f a _).mp le_rfl B
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
