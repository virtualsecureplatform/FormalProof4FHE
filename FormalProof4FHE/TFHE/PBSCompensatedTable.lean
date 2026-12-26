module
public import FormalProof4FHE.TFHE.PBSCompensatedQuote
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
def at42 : Margin.Quote 42 :=
  quote ⟨⟨13960,by decide,by decide⟩,⟨13997,by decide,by decide⟩,by decide⟩ 222 42 239
    (65419/2^229) (by decide +kernel)

def at44 : Margin.Quote 44 :=
  quote ⟨⟨13960,by decide,by decide⟩,⟨13997,by decide,by decide⟩,by decide⟩ 222 44 217
    (39694/2^223) (by decide +kernel)

def at46 : Margin.Quote 46 :=
  quote ⟨⟨13404,by decide,by decide⟩,⟨13439,by decide,by decide⟩,by decide⟩ 204 46 198
    (50548/2^204) (by decide +kernel)

def at48 : Margin.Quote 48 :=
  quote ⟨⟨12892,by decide,by decide⟩,⟨12926,by decide,by decide⟩,by decide⟩ 187 48 181
    (51044/2^187) (by decide +kernel)

def at55 : Margin.Quote 55 :=
  quote ⟨⟨11222,by decide,by decide⟩,⟨11252,by decide,by decide⟩,by decide⟩ 142 55 135
    (41148/2^141) (by decide +kernel)

def at69 : Margin.Quote 69 :=
  quote ⟨⟨8808,by decide,by decide⟩,⟨8831,by decide,by decide⟩,by decide⟩ 89 69 82
    (42363/2^88) (by decide +kernel)

def at70 : Margin.Quote 70 :=
  quote ⟨⟨8700,by decide,by decide⟩,⟨8723,by decide,by decide⟩,by decide⟩ 87 70 80
    (64432/2^86) (by decide +kernel)

def at71 : Margin.Quote 71 :=
  quote ⟨⟨8568,by decide,by decide⟩,⟨8591,by decide,by decide⟩,by decide⟩ 84 71 77
    (45369/2^83) (by decide +kernel)

def at72 : Margin.Quote 72 :=
  quote ⟨⟨8426,by decide,by decide⟩,⟨8448,by decide,by decide⟩,by decide⟩ 82 72 75
    (59322/2^81) (by decide +kernel)

def at73 : Margin.Quote 73 :=
  quote ⟨⟨8312,by decide,by decide⟩,⟨8334,by decide,by decide⟩,by decide⟩ 80 73 72
    (36227/2^78) (by decide +kernel)

def at74 : Margin.Quote 74 :=
  quote ⟨⟨8190,by decide,by decide⟩,⟨8212,by decide,by decide⟩,by decide⟩ 78 74 70
    (41446/2^76) (by decide +kernel)

def at75 : Margin.Quote 75 :=
  quote ⟨⟨8042,by decide,by decide⟩,⟨8063,by decide,by decide⟩,by decide⟩ 75 75 68
    (44541/2^74) (by decide +kernel)

def at76 : Margin.Quote 76 :=
  quote ⟨⟨7956,by decide,by decide⟩,⟨7977,by decide,by decide⟩,by decide⟩ 73 76 66
    (45125/2^72) (by decide +kernel)

def at77 : Margin.Quote 77 :=
  quote ⟨⟨7842,by decide,by decide⟩,⟨7863,by decide,by decide⟩,by decide⟩ 72 77 64
    (43264/2^70) (by decide +kernel)

def at78 : Margin.Quote 78 :=
  quote ⟨⟨7732,by decide,by decide⟩,⟨7753,by decide,by decide⟩,by decide⟩ 70 78 62
    (39341/2^68) (by decide +kernel)

def at79 : Margin.Quote 79 :=
  quote ⟨⟨7624,by decide,by decide⟩,⟨7644,by decide,by decide⟩,by decide⟩ 68 79 60
    (33990/2^66) (by decide +kernel)

def at80 : Margin.Quote 80 :=
  quote ⟨⟨7518,by decide,by decide⟩,⟨7538,by decide,by decide⟩,by decide⟩ 66 80 59
    (56061/2^65) (by decide +kernel)

def at81 : Margin.Quote 81 :=
  quote ⟨⟨7416,by decide,by decide⟩,⟨7436,by decide,by decide⟩,by decide⟩ 65 81 57
    (44179/2^63) (by decide +kernel)

def at82 : Margin.Quote 82 :=
  quote ⟨⟨7316,by decide,by decide⟩,⟨7336,by decide,by decide⟩,by decide⟩ 63 82 55
    (33343/2^61) (by decide +kernel)

def at83 : Margin.Quote 83 :=
  quote ⟨⟨7216,by decide,by decide⟩,⟨7235,by decide,by decide⟩,by decide⟩ 62 83 54
    (48269/2^60) (by decide +kernel)

def at84 : Margin.Quote 84 :=
  quote ⟨⟨7122,by decide,by decide⟩,⟨7141,by decide,by decide⟩,by decide⟩ 60 84 52
    (33625/2^58) (by decide +kernel)

def at85 : Margin.Quote 85 :=
  quote ⟨⟨7028,by decide,by decide⟩,⟨7047,by decide,by decide⟩,by decide⟩ 59 85 51
    (45136/2^57) (by decide +kernel)

def at86 : Margin.Quote 86 :=
  quote ⟨⟨6936,by decide,by decide⟩,⟨6955,by decide,by decide⟩,by decide⟩ 58 86 50
    (58485/2^56) (by decide +kernel)
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
