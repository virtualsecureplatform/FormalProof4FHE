module
public import FormalProof4FHE.TFHE.PBSApertureGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Aperture
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)
variable {f : ℕ → ℝ}

theorem criteria (hd : 42 ≤ d) (hf : controls rows t b d f) (hc : tests 51 f) :
    Response.within rows t b d 51 := by
  intro n hl hu
  obtain ⟨j,hj,r,hr,h₂,hn,hg⟩ := Window.schedule (g := n) (p := 1) (a := 4096)
    (by decide) (by omega) (by omega)
  have he : Window.point 4096 j r = 2^(13+j) := by
    rw [Window.point,show r = 2 by omega,pow_add,←mul_assoc]
    norm_num
  rw [he] at hn hg
  have hm := smaller rows t b d (ceiling rows t b d) hf
  have hp := ((sum rows t b d hm n).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i _ _ => (hm i).1))).trans (paid rows t d hd hc j hj)
  have ht : (2:ℝ)^(13+j) ≤ 2*n := by
    rw [one_mul] at hg
    exact_mod_cast hg
  linarith only [hp,ht,Nat.cast_nonneg (α := ℝ) n]

set_option exponentiation.threshold 8192 in
theorem every (hd : 42 ≤ d) (hu : d ≤ 55) {e : ℕ} (h : Mixed.witness d e)
    (he : 64 ≤ e) (hf : controls rows t b d f) (hc : tests 51 f) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) := by
  refine Response.all rows t b d hd hu h ?_ (criteria rows t b d hd hf hc) n
  have h₀ : (1:ℝ)/2^e ≤ 1/2^64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  unfold Response.limit
  refine le_trans (b := 2786 * (2 * (1/2^64:ℝ) + 1/2^2075)) ?_ (by norm_num)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num)) le_rfl) (by norm_num)
end Circuit.Aperture
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
