module
public import FormalProof4FHE.TFHE.PBSChronologyTicks
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n d c : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)
set_option exponentiation.threshold 1024

theorem per_gate (h₀ : 55 ≤ d) (hd : d ≤ 256) (hr : Coupled.Rate d c)
    (k u : ℕ) (hu : u ≤ 79) (h₁ : amount c 1 ≤ 2^(79-u))
    (hk : amount c k ≤ k * 2^(79-u)) (os : List Op) (h : (Cone.distinct n os).length ≤ k) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      (Cone.distinct n os).length * (1/2^u) := by
  let g := (Cone.distinct n os).length
  by_cases hg : g = 0
  · refine le_trans (measureReal_mono fun v hv => Tilt.compact bits t h₀ os v hv) ?_
    change (Cone.distinct n os).length = 0 at hg
    have he : (fun v => Tilt.failure bits t d (Cone.distinct n os) v) = (∅ : Set (Batch (n+1))) := by
      ext v
      simp [Tilt.failure,hg]
      exact id
    change (stockLaw rows (n+1)).real (fun v => Tilt.failure bits t d (Cone.distinct n os) v) ≤ _
    rw [he,measureReal_empty]
    positivity
  have hh : (amount c g:ℝ) ≤ (g:ℝ) * 2^(79-u) := by
    exact_mod_cast interval _ _ _ h₁ hk g (by omega) h
  refine (rounded bits rows t h₀ hd hr os).trans
    ((div_le_div_of_nonneg_right hh (by positivity)).trans ?_)
  rw [show (2:ℝ)^79 = 2^(79-u)*2^u by rw [← pow_add,Nat.sub_add_cancel hu]]
  rw [mul_comm (g:ℝ),mul_div_mul_left _ _ (by positivity : (2:ℝ)^(79-u) ≠ 0),mul_one_div]

theorem joint_one (h₀ : 55 ≤ d) (hd : d ≤ 256) (hr : Coupled.Rate d c)
    (k : ℕ) (hk : amount c k ≤ 2^39) (os : List Op) (h : (Cone.distinct n os).length ≤ k) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤ 1/2^40 := by
  have hh : (amount c (Cone.distinct n os).length:ℝ) ≤ 2^39 := by
    exact_mod_cast (amount_mono _ h).trans hk
  refine (rounded bits rows t h₀ hd hr os).trans ?_
  exact (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^79)).trans (by norm_num)
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
