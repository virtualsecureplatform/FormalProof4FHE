module
public import FormalProof4FHE.TFHE.PBSCountdownPay
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Countdown
open Triple.Dormant
open Backward
variable {K Z : Type} [Fintype K] [MeasurableSpace K] [Fintype Z]
  (ν : Measure K) (T : K → Z → Z) (B A : K → Z → Prop)

/-- Remove every frame that reaches the failure set within the first h steps. -/
def outside (h n : ℕ) (a : K) (y : Z) :=
  ¬reach T B A h a y ∧ reach T B A n a y

omit [Fintype Z] [Fintype K] [MeasurableSpace K] in
theorem nested (h n : ℕ) (hn : h ≤ n) (a : K) (y : Z)
    (hh : reach T B A h a y) : reach T B A n a y := by
  obtain ⟨i,hi,he⟩ := (hit T B A a y h).mp hh
  exact (hit T B A a y n).mpr ⟨i,hi.trans_le hn,he⟩

omit [Fintype Z] [Fintype K] [MeasurableSpace K] in
theorem cut (h n : ℕ) (a : K) (y : Z) : flag (reach T B A n a y) =
    flag (reach T B A (min h n) a y) + flag (outside T B A h n a y) := by
  by_cases hf : reach T B A h a y
  · rw [flag_false (fun hx : outside T B A h n a y => hx.1 hf),add_zero]
    rcases le_total h n with hn|hn
    · rw [min_eq_left hn,flag_true hf,flag_true (nested T B A h n hn a y hf)]
    rw [min_eq_right hn]
  have hl : ¬reach T B A (min h n) a y :=
    fun hx => hf (nested T B A _ _ (min_le_left _ _) a y hx)
  rw [flag_false hl,zero_add,outside,and_iff_right hf]

theorem peel (h n : ℕ) :
    mass ν (layer T B A n) =
      mass ν (layer T B A (min h n)) + drift ν T B A (outside T B A h n) := by
  have he : drift ν T B A (reach T B A n) =
      drift ν T B A (reach T B A (min h n)) + drift ν T B A (outside T B A h n) := by
    simp only [drift,Backward.average,cut T B A h n,mul_add,Finset.expect_add_distrib,Finset.sum_add_distrib]
  rw [first_hit,first_hit,he,add_assoc]

theorem early_layer (h n : ℕ) :
    mass ν (layer T B A (min h n)) ≤ mass ν (reach T B A (h+1)) := by
  rw [by_layer]
  exact Finset.single_le_sum (f := fun i => mass ν (layer T B A i))
    (fun _ _ => mass_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left h n)))
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
