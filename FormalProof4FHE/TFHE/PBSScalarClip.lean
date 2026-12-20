module
public import FormalProof4FHE.TFHE.PBSScalarPoint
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

theorem dominated (f : Frame → ℝ) :
    cap t d k f ≤ 311 * 𝔼 y, max (f y) 0 := by
  apply cap_le t d k (mul_nonneg (by norm_num)
    (Finset.expect_nonneg fun _ _ => le_max_right _ _))
  intro a
  exact (Finset.expect_le_expect (fun u _ => upper _ (le_max_right _ _) (le_max_left _ _))).trans
    (positive_mean (secret k.1) a.1 f)

theorem le_clipped (j : ℕ) :
    cost rows t d j ≤ 311 * Response.excess rows t d j := by
  rw [Response.excess,←Response.mean_mul]
  exact Response.mean_le rows fun a => dominated t d a _

theorem by_phase (hd : 42 ≤ d) (hu : d ≤ 55) {e : ℕ}
    (h : Mixed.witness d e) (he : 64 ≤ e)
    (hc : Aperture.tests 51 (cost rows t d)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  Aperture.every rows t b d hd hu h he (controls rows t b d hd) hc n
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
