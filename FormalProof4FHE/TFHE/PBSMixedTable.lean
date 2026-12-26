module
public import FormalProof4FHE.TFHE.PBSMixedSchedule
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
set_option maxRecDepth 8000

def bands : List Cut :=
  [⟨51,⟨10789,by decide,by decide⟩,140,118,251,249⟩,
   ⟨57,⟨9535,by decide,by decide⟩,110,149,252,250⟩,
   ⟨62,⟨8658,by decide,by decide⟩,92,164,248,247⟩,
   ⟨66,⟨8047,by decide,by decide⟩,80,175,247,246⟩,
   ⟨69,⟨7630,by decide,by decide⟩,73,182,247,245⟩,
   ⟨72,⟨7247,by decide,by decide⟩,66,187,245,244⟩,
   ⟨75,⟨6894,by decide,by decide⟩,60,191,244,243⟩,
   ⟨78,⟨6565,by decide,by decide⟩,55,195,243,242⟩,
   ⟨80,⟨6359,by decide,by decide⟩,53,199,244,243⟩,
   ⟨82,⟨6161,by decide,by decide⟩,50,201,243,242⟩,
   ⟨84,⟨5974,by decide,by decide⟩,47,204,243,242⟩,
   ⟨86,⟨5794,by decide,by decide⟩,45,206,243,242⟩,
   ⟨88,⟨5623,by decide,by decide⟩,43,208,243,242⟩,
   ⟨91,⟨5380,by decide,by decide⟩,40,210,242,241⟩,
   ⟨94,⟨5151,by decide,by decide⟩,37,213,242,241⟩,
   ⟨97,⟨4935,by decide,by decide⟩,35,215,242,241⟩,
   ⟨99,⟨4800,by decide,by decide⟩,33,218,243,242⟩,
   ⟨103,⟨4542,by decide,by decide⟩,31,219,242,241⟩,
   ⟨106,⟨4361,by decide,by decide⟩,29,222,243,242⟩,
   ⟨110,⟨4134,by decide,by decide⟩,27,224,243,242⟩,
   ⟨115,⟨3873,by decide,by decide⟩,24,227,243,242⟩,
   ⟨121,⟨3588,by decide,by decide⟩,22,230,243,243⟩,
   ⟨130,⟨3207,by decide,by decide⟩,19,233,244,243⟩,
   ⟨147,⟨2613,by decide,by decide⟩,16,237,244,244⟩]

theorem ready : verify 244 bands 42 := by decide +kernel

theorem charge :
    1/(2:ℚ)^896 + total 244 2 bands ≤ 1/2^236 ∧
    1/(2:ℚ)^896 + total 244 1 bands ≤ 1/2^237 := by decide +kernel
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
