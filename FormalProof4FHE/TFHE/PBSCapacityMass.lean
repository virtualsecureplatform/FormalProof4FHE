module
public import FormalProof4FHE.TFHE.PBSCapacityPopulation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

variable {X Y : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- A prefix cell includes all samples giving the same answers as x.
No independence or uniformity hypothesis on the measure is used. -/
def matching (x : X) (fs : List (X → Y)) := {y | ∀ f ∈ fs, f y = f x}

theorem matching_le (x : X) (fs : List (X → Y)) (f : X → Y) :
    μ.real (matching x (f::fs)) ≤ μ.real (matching x fs) :=
  measureReal_mono (fun _ h g hg => h g (List.mem_cons_of_mem f hg))

theorem point_le (x : X) (fs : List (X → Y)) : μ.real {x} ≤ μ.real (matching x fs) := by
  refine measureReal_mono ?_
  rintro _ rfl
  exact fun _ _ => rfl

open Classical in
def low (b : ℕ) (x : X) : List (X → Y) → ℕ
  | [] => 0
  | f::fs => (if 2^b * μ.real (matching x (f::fs)) ≤ μ.real (matching x fs)
    then 1 else 0) + low b x fs

theorem product_le (b : ℕ) (x : X) (fs : List (X → Y)) :
    2^(b * low μ b x fs) * μ.real (matching x fs) ≤ 1 := by
  induction fs with
  | nil => simp [low,matching]
  | cons f fs ih =>
    rw [low]
    split
    next hh =>
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm b,pow_add,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans ih
    rw [Nat.zero_add]
    exact (mul_le_mul_of_nonneg_left (matching_le μ x fs f) (by positivity)).trans ih

theorem atom_bound (b : ℕ) (x : X) (fs : List (X → Y)) (k : ℕ) (h : k ≤ b * low μ b x fs) :
    μ.real {x} ≤ 1/2^k := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (product_le μ b x fs)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) h) (point_le μ x fs)
    measureReal_nonneg (by positivity)

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
