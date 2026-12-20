module
public import FormalProof4FHE.TFHE.PBSRippleCharge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ripple
open Double Triple.Dormant Fiber Priority Cascade
open Merge (Frame Key advanceState)
open Backward (danger)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192
open Response (unpaid accumulated future localCost)
open Aperture (controls)

variable {f : ℕ → ℝ}

theorem paid (hd : 42 ≤ d) (hu : d ≤ 55) (hf : controls rows t b d f) (i n : ℕ) :
    accumulated (Response.correction rows t b d) i n ≤
      311/2^49 + ∑ j ∈ Finset.Ico 5272 n, f j := by
  induction n generalizing i with
  | zero =>
    exact (block rows t b hd hu i (by decide : 0 ≤ 5272)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hf j).1))
  | succ n ih =>
    by_cases hn : n < 5272
    · exact (block rows t b hd hu i hn).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hf j).1))
    rw [Response.accumulate,Finset.sum_Ico_succ_top (le_of_not_gt hn)]
    exact (add_le_add ((hf n).2 i) (ih (i+1))).trans_eq (by ring)

def tests (f : ℕ → ℝ) := ∀ j < 28,
  (∑ i ∈ Finset.Ico 5272 (2^(13+j)), f i) ≤
    (2:ℝ)^(13+j) * (1/2^41 - 1/2^52) - 311/2^49

theorem criteria (hd : 42 ≤ d) (hk : d ≤ 55) (hf : controls rows t b d f) (hc : tests f) :
    Response.within rows t b d 51 := by
  intro n hl hu
  obtain ⟨j,hj,r,hr,h₂,hn,hg⟩ := Window.schedule (g := n) (p := 1) (a := 4096)
    (by decide) (by omega) (by omega)
  have he : Window.point 4096 j r = 2^(13+j) := by
    rw [Window.point,show r = 2 by omega,pow_add,←mul_assoc]
    norm_num
  rw [he] at hn hg
  have hp := paid rows t b hd hk hf 0 n
  have hle : (∑ i ∈ Finset.Ico 5272 n, f i) ≤
      (2:ℝ)^(13+j) * (1/2^41 - 1/2^52) - 311/2^49 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hn)
      (fun i _ _ => (hf i).1)).trans (hc j hj)
  unfold Response.shared
  have ht : (2:ℝ)^(13+j) ≤ 2*n := by
    rw [one_mul] at hg
    exact_mod_cast hg
  linarith only [hp,hle,ht,Nat.cast_nonneg (α := ℝ) n]

set_option exponentiation.threshold 8192 in
theorem via (hd : 42 ≤ d) (hu : d ≤ 55) {e : ℕ} (h : Mixed.witness d e)
    (he : 64 ≤ e) (hf : controls rows t b d f) (hc : tests f) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) := by
  refine Response.all rows t b d hd hu h ?_ (criteria rows t b hd hu hf hc) n
  have h₀ : (1:ℝ)/2^e ≤ 1/2^64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  unfold Response.limit
  refine le_trans (b := 2786 * (2 * (1/2^64:ℝ) + 1/2^2075)) ?_ (by norm_num)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num)) le_rfl) (by norm_num)
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
