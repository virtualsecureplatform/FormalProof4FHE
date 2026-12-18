import FormalProof4FHE.TFHE.PBSNormal

open FormalProof4FHE.TFHE.PBSCheck

namespace FormalProof4FHETest.PBSNormal

private def fresh (p : Params) : Params := { p with inputMSE := p.bkSD^2 }

private def passes (p : Params) (o : Normal.Options := {}) :=
  Normal.check p o 40 (Normal.bounds p o 40)

example : passes (fresh tfhepp) = true := by decide +kernel
example : passes (fresh python128) = true := by decide +kernel
example : passes { tfhepp with inputMSE := 1/2^13 } = true := by decide +kernel
example : passes { tfhepp with inputMSE := 1/2^11 } = false := by decide +kernel
example : passes { tfhepp with inputMSE := 1/2^12 } = true := by decide +kernel
example : passes { tfhepp with inputMSE := 1/2^12 } { calls := 32 } = false := by decide +kernel
example : passes tfhepp { calls := 0 } = false := by decide +kernel
example : passes tfhepp { addressBias := 2^29 } = false := by decide +kernel
example : passes tfhepp { outputBias := 2^29 } = false := by decide +kernel
example : passes tfhepp { fftVariance := 1/2^11 } = false := by decide +kernel
example : passes tfhepp { fftVariance := -1/2^30 } = false := by decide +kernel
example : Normal.check tfhepp {} 40 ⟨0,0⟩ = false := by decide +kernel
example : Normal.fits ⟨1/1000,1/8⟩ (-1) = false := by decide +kernel

end FormalProof4FHETest.PBSNormal
