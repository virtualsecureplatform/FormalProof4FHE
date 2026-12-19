module
public import FormalProof4FHE.TFHE.PBSPairedFive
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
/-- Mean square of one integer polynomial in coefficient space. -/
def rms (a : Poly) := Real.sqrt ((∑ i, (a i:ℝ)^2)/1024)

theorem nonneg (a : Poly) : 0 ≤ rms a := Real.sqrt_nonneg _
theorem square (a : Poly) : rms a ^ 2 = (∑ i, (a i:ℝ)^2)/1024 :=
  Real.sq_sqrt (by positivity)

theorem spectrum (a : Poly) : Fourier.Energy (transform a) (rms a) := by
  refine ⟨nonneg a,?_⟩
  rw [parseval,mul_pow,square]
  exact le_of_eq (by ring)

def eps := transformError stageTol
theorem eps_nonneg : 0 ≤ eps := transformError_nonneg (by norm_num [stageTol])

theorem forward (f : Arithmetic) (a : Poly) :
    Fourier.Energy (expand (f.encode a) - transform a) (eps*rms a) := by
  refine ⟨mul_nonneg eps_nonneg (nonneg _),?_⟩
  change power (expand (f.encode a) - transform a) ≤ _
  rw [← transform_packed,← expand_sub,expand_energy]
  refine (mul_le_mul_of_nonneg_left ((f.encode_at le_rfl a).error
    (by norm_num [stageTol])) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [twist_energy,mul_pow,mul_pow,square,eps]
  ring

theorem energy (f : Arithmetic) (a : Poly) :
    Fourier.Energy (expand (f.encode a)) ((1+eps)*rms a) := by
  rw [add_mul,one_mul]
  have h := (spectrum a).add (forward f a)
  rwa [add_sub_cancel] at h
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
