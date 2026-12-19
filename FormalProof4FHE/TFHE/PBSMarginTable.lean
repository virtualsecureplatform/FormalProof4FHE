module
public import FormalProof4FHE.TFHE.PBSMarginQuote
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
def at42 : Quote 42 :=
  quote ⟨14000,by decide,by decide⟩ 222 42 228 (33496/2^228) (by decide +kernel)

def at44 : Quote 44 :=
  quote ⟨13622,by decide,by decide⟩ 212 44 206 (37707/2^212) (by decide +kernel)

def at46 : Quote 46 :=
  quote ⟨13024,by decide,by decide⟩ 194 46 188 (64619/2^194) (by decide +kernel)

def at48 : Quote 48 :=
  quote ⟨12472,by decide,by decide⟩ 177 48 171 (45200/2^177) (by decide +kernel)

def at55 : Quote 55 :=
  quote ⟨10824,by decide,by decide⟩ 133 55 127 (51111/2^133) (by decide +kernel)

def at69 : Quote 69 :=
  quote ⟨8460,by decide,by decide⟩ 83 69 76 (52385/2^82) (by decide +kernel)

def at70 : Quote 70 :=
  quote ⟨8326,by decide,by decide⟩ 81 70 73 (36933/2^79) (by decide +kernel)

def at71 : Quote 71 :=
  quote ⟨8194,by decide,by decide⟩ 78 71 71 (48299/2^77) (by decide +kernel)

def at72 : Quote 72 :=
  quote ⟨8068,by decide,by decide⟩ 76 72 69 (58835/2^75) (by decide +kernel)

def at73 : Quote 73 :=
  quote ⟨7942,by decide,by decide⟩ 74 73 66 (33513/2^72) (by decide +kernel)

def at74 : Quote 74 :=
  quote ⟨7822,by decide,by decide⟩ 72 74 64 (35831/2^70) (by decide +kernel)

def at75 : Quote 75 :=
  quote ⟨7704,by decide,by decide⟩ 70 75 62 (36076/2^68) (by decide +kernel)

def at76 : Quote 76 :=
  quote ⟨7588,by decide,by decide⟩ 68 76 60 (34313/2^66) (by decide +kernel)

def at77 : Quote 77 :=
  quote ⟨7476,by decide,by decide⟩ 66 77 59 (61849/2^65) (by decide +kernel)

def at78 : Quote 78 :=
  quote ⟨7366,by decide,by decide⟩ 64 78 57 (52967/2^63) (by decide +kernel)

def at79 : Quote 79 :=
  quote ⟨7258,by decide,by decide⟩ 63 79 55 (43198/2^61) (by decide +kernel)

def at80 : Quote 80 :=
  quote ⟨7154,by decide,by decide⟩ 61 80 53 (33647/2^59) (by decide +kernel)

def at81 : Quote 81 :=
  quote ⟨7052,by decide,by decide⟩ 60 81 52 (50172/2^58) (by decide +kernel)

def at82 : Quote 82 :=
  quote ⟨6954,by decide,by decide⟩ 58 82 50 (35876/2^56) (by decide +kernel)
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
