module
public import FormalProof4FHE.TFHE.PBSProfileTally
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
open scoped Classical
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    [Fintype Y]

theorem all (ν : Measure Ω) [IsFiniteMeasure ν] (L : List Step) (g : Step → Ω → Y)
    (B : Y → Prop) {b : ℝ} (hb : ∀ j, ν.real {w | B (g j w)} ≤ b) :
    portion B (tally (allHits ν g) L) ≤ L.length * b := by
  induction L with
  | nil => simp [portion,tally]
  | cons j L ih =>
    rw [split,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ b]
    refine add_le_add (le_trans ?_ (hb j)) ih
    have he := exactly ν (fun _ => True) (g j) B
    simpa only [portion,allHits,Transport.mass,true_and] using he.symm.le

def excess (m q : Y → ℝ) (k : ℝ) := ∑ y, max (m y - k*q y) 0
def pairs (m q : Y → ℝ) := ∑ y, m y ^ 2 / q y

theorem price (B : Y → Prop) (m q : Y → ℝ) (k : ℝ) :
    portion B m ≤ k * portion B q + excess m q k := by
  rw [portion,portion,excess,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : B y
  · rw [ite_eq_left hy,ite_eq_left hy,add_comm]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  rw [ite_eq_right hy,ite_eq_right hy,mul_zero,zero_add]
  exact le_max_right _ _

theorem square (m q : Y → ℝ) {k : ℝ} (hk : 0 < k) (hq : ∀ y, 0 ≤ q y)
    (hs : ∀ y, q y = 0 → m y = 0) :
    excess m q k ≤ pairs m q / (4*k) := by
  rw [excess,pairs,Finset.sum_div]
  exact Finset.sum_le_sum fun y _ => Transport.quadratic k hk _ _ (hq y) (hs y)

omit [Fintype Y] in
theorem support (m q : Step → Y → ℝ) (hq : ∀ j y, 0 ≤ q j y)
    (hs : ∀ j y, q j y = 0 → m j y = 0)
    (L : List Step) (y : Y) (h : tally q L y = 0) : tally m L y = 0 := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [tally,add_eq_zero_iff_of_nonneg (hq j y) (tally_nonneg q hq L y)] at h
    rw [tally,hs _ _ h.1,ih h.2,zero_add]
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
