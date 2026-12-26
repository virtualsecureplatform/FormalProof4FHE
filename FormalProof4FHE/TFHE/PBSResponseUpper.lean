module
public import FormalProof4FHE.TFHE.PBSResponseRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Response
open Triple.Dormant
set_option exponentiation.threshold 8192
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Fixed) (z : Frame)

theorem paid (hd : 42 ≤ d) {e : ℕ} (h : Mixed.witness d e) (n : ℕ) :
    accumulated (localCost rows t b d) 0 n ≤ n * limit e := by
  refine (Finset.sum_le_sum fun i _ => local_le rows t b d hd h _ _).trans_eq ?_
  simp

theorem first_bound (hd : 42 ≤ d) (hu : d ≤ 55) :
    Window.risk rows t b d 0 ≤ 1/2^63 := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (Merge.head rows t b hd hu)
  rintro w ⟨_,i,hi,hn⟩
  exact (Nat.eq_zero_of_le_zero hi) ▸ hn

/-- The two sides differ only by quantities bounded from the
primitive laws. No conditioning on a successful history is required. -/
theorem sandwich (hd : 42 ≤ d) (hu : d ≤ 55) {e : ℕ} (h : Mixed.witness d e) (n : ℕ) :
    shared rows t b d n ≤ Window.price rows t b d n ∧
    Window.price rows t b d n ≤
      Overflow.entry + n * limit e + shared rows t b d n := by
  refine ⟨lower rows t b d hd n,(Window.above rows t b hd n).trans ?_⟩
  rw [exact_cost rows t b d hd,Overflow.entry,add_assoc,add_assoc]
  exact add_le_add le_rfl (add_le_add (first_bound rows t b d hd hu)
    (add_le_add (paid rows t b d hd h n) le_rfl))

theorem suffices_at (hd : 42 ≤ d) (hu : d ≤ 55) {e : ℕ} (h : Mixed.witness d e) {n : ℕ}
    {v : ℝ} (hv : limit e ≤ v)
    (hc : shared rows t b d n ≤ n * (1/2^40-v)) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) := by
  refine (sandwich rows t b d hd hu h n).2.trans ?_
  rw [Nat.cast_succ]
  have hm := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hm,hc,show Overflow.entry ≤ 1/2^40 by norm_num [Overflow.entry]]
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
