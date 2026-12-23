module
public import FormalProof4FHE.TFHE.PBSRMSNumeric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
def use42 : Dyadic.Rate := ⟨13438,by decide,by decide⟩
theorem bill42 : bill use42 213 42 ≤ 1/2^197 :=
  checked use42 213 (k := 207) (by decide +kernel)

def use44 : Dyadic.Rate := ⟨12811,by decide,by decide⟩
theorem bill44 : bill use44 193 44 ≤ 1/2^177 :=
  checked use44 193 (k := 187) (by decide +kernel)

def use46 : Dyadic.Rate := ⟨12230,by decide,by decide⟩
theorem bill46 : bill use46 175 46 ≤ 1/2^159 :=
  checked use46 175 (k := 169) (by decide +kernel)

def use48 : Dyadic.Rate := ⟨11691,by decide,by decide⟩
theorem bill48 : bill use48 160 48 ≤ 1/2^143 :=
  checked use48 160 (k := 153) (by decide +kernel)

def use55 : Dyadic.Rate := ⟨10082,by decide,by decide⟩
theorem bill55 : bill use55 119 55 ≤ 1/2^102 :=
  checked use55 119 (k := 112) (by decide +kernel)

def use64 : Dyadic.Rate := ⟨8488,by decide,by decide⟩
theorem bill64 : bill use64 85 64 ≤ 1/2^68 :=
  checked use64 85 (k := 78) (by decide +kernel)

def use67 : Dyadic.Rate := ⟨8045,by decide,by decide⟩
theorem bill67 : bill use67 77 67 ≤ 1/2^60 :=
  checked use67 77 (k := 70) (by decide +kernel)

def use69 : Dyadic.Rate := ⟨7770,by decide,by decide⟩
theorem bill69 : bill use69 72 69 ≤ 1/2^55 :=
  checked use69 72 (k := 65) (by decide +kernel)

def use70 : Dyadic.Rate := ⟨7637,by decide,by decide⟩
theorem bill70 : bill use70 70 70 ≤ 1/2^53 :=
  checked use70 70 (k := 63) (by decide +kernel)

def use71 : Dyadic.Rate := ⟨7508,by decide,by decide⟩
theorem bill71 : bill use71 68 71 ≤ 1/2^50 :=
  checked use71 68 (k := 60) (by decide +kernel)

def use72 : Dyadic.Rate := ⟨7383,by decide,by decide⟩
theorem bill72 : bill use72 66 72 ≤ 1/2^48 :=
  checked use72 66 (k := 58) (by decide +kernel)

def use73 : Dyadic.Rate := ⟨7260,by decide,by decide⟩
theorem bill73 : bill use73 64 73 ≤ 1/2^46 :=
  checked use73 64 (k := 56) (by decide +kernel)

def use74 : Dyadic.Rate := ⟨7141,by decide,by decide⟩
theorem bill74 : bill use74 62 74 ≤ 1/2^44 :=
  checked use74 62 (k := 54) (by decide +kernel)

def use75 : Dyadic.Rate := ⟨7025,by decide,by decide⟩
theorem bill75 : bill use75 60 75 ≤ 1/2^43 :=
  checked use75 60 (k := 53) (by decide +kernel)

def use76 : Dyadic.Rate := ⟨6912,by decide,by decide⟩
theorem bill76 : bill use76 59 76 ≤ 1/2^41 :=
  checked use76 59 (k := 51) (by decide +kernel)
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
