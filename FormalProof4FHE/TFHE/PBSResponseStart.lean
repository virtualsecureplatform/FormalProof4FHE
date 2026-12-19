module
public import FormalProof4FHE.TFHE.PBSResponseHead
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
variable (d : ℕ) (k : Fixed) (z : Frame)

def twoCost (a : ℝ) (e : ℕ) := (6964 + a^2 * (2 * (1/2^e)))/(2*a)

theorem two (hd : 42 ≤ d) {e : ℕ} (h : Mixed.witness d e)
    {a : ℝ} (ha : 0 < a) : running rows t d 2 ≤ twoCost a e := by
  rw [running,Finset.sum_range_succ,Finset.sum_range_one,zero,zero_add]
  exact (one_bound rows t d).trans (Backward.second rows t hd h ha)

theorem three (hd : 42 ≤ d) {e : ℕ} (h : Mixed.witness d e)
    {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    running rows t d 3 ≤ twoCost a e +
      (6964 + v^2 * (2*(1/2^e) + twoCost a e))/(2*v) := by
  have hm : Backward.mass μ (Backward.danger t d 2) ≤ 2*(1/2^e) + twoCost a e := by
    rw [Backward.danger,Backward.unfold_mass]
    refine add_le_add ?_ (Backward.second rows t hd h ha)
    simp only [Backward.reach,and_false,or_false]
    exact Backward.one rows t hd h
  rw [running,Finset.sum_range_succ]
  refine add_le_add (two rows t d hd h ha) ((after_step rows t d 2).trans ?_)
  rw [le_div_iff₀' (by positivity)]
  exact (Backward.transfer rows t (Backward.danger t d 2) hv.le).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (sq_nonneg _)))

theorem three42 : running rows t 42 3 ≤ 1/2^43 :=
  (three rows t 42 (by decide) Compensated.reference42 (by positivity : (0:ℝ) < 2^112)
    (by positivity : (0:ℝ) < 2^56)).trans (by norm_num [twoCost])

theorem three44 : running rows t 44 3 ≤ 1/2^41 :=
  (three rows t 44 (by decide) Compensated.reference44 (by positivity : (0:ℝ) < 2^109)
    (by positivity : (0:ℝ) < 2^55)).trans (by norm_num [twoCost])

theorem two48 : running rows t 48 2 ≤ 1/2^78 :=
  (two rows t 48 (by decide) Compensated.reference48 (by positivity : (0:ℝ) < 2^91)).trans
    (by norm_num [twoCost])
end Circuit.Response
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
