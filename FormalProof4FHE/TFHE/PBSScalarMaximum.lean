module
public import FormalProof4FHE.TFHE.PBSScalarExact
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Scalar
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)

local notation "κ" => attach k 0

variable {r : ℝ} {g : Z × Bool → ℝ} {f : Frame → ℝ}

theorem upper (P : Prop) {v : ℝ} (hr : 0 ≤ r) (hv : v ≤ r) :
    flag P * v ≤ r := by
  by_cases h : P
  · rwa [flag_true h,one_mul]
  rwa [flag_false h,zero_mul]

theorem seed_le (hr : 0 ≤ r) (hg : ∀ a, g a ≤ r) : seed rows t b k g ≤ r := by
  have hs : (∑ e, (entryLaw rows).real {e}) = 1 := by simp
  unfold seed
  refine (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty (fun x _ => upper _ hr (hg _)))
      measureReal_nonneg).trans_eq ?_
  rw [←Finset.sum_mul,hs,one_mul]

theorem row_le (hr : 0 ≤ r) (hf : ∀ y, f y ≤ r) (a) :
    rowValue t d k f a ≤ r :=
  Finset.expect_le Finset.univ_nonempty fun _ _ => upper _ hr (hf _)

theorem step_le (hr : 0 ≤ r) (hg : ∀ a, g a ≤ r) (a) :
    step t d k g a ≤ r := by
  apply row_le t d k hr _ a
  intro y
  unfold project
  split
  · apply hg
  exact hr

theorem iterate_le (hr : 0 ≤ r) (hf : ∀ a, rowValue t d k f a ≤ r)
    (i : ℕ) (a) : iterate t d k f i a ≤ r := by
  induction i generalizing a with
  | zero => exact hf a
  | succ i ih => exact step_le t d k hr ih a
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
