module
public import FormalProof4FHE.TFHE.PBSResponseLaw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

theorem mean_le {f g : Fixed → ℝ} (h : ∀ k, f k ≤ g k) :
    mean rows f ≤ mean rows g :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) measureReal_nonneg

theorem mean_add (f g : Fixed → ℝ) :
    mean rows (fun k => f k + g k) = mean rows f + mean rows g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem mean_mul (a : ℝ) (f : Fixed → ℝ) :
    mean rows (fun k => a * f k) = a * mean rows f := by
  simp only [mean,Finset.mul_sum,mul_left_comm a]

theorem mean_sum {X : Type} (s : Finset X) (f : X → Fixed → ℝ) :
    mean rows (fun k => ∑ x ∈ s, f x k) = ∑ x ∈ s, mean rows (f x) := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_comm

theorem average (e : Frame → Key → Prop) :
    mean rows (fun k => 𝔼 z, 𝔼 W, flag (e z (attach k W))) =
      𝔼 z, (μ).real {w | e z w} := by
  rw [Merge.exchange, sum_eq]
  exact congrArg (mean rows) (funext fun _ => Finset.expect_comm _ _ _)

theorem one (e : Key → Prop) :
    mean rows (fun k => 𝔼 W, flag (e (attach k W))) = (μ).real (Set.ofPred e) := by
  have he := average rows (fun _ => e)
  simpa only [Fintype.expect_const] using he
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
