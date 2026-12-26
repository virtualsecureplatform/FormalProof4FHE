module
public import FormalProof4FHE.TFHE.PBSDyadicNumeric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
def use42 : Rate := ⟨12951,by decide,by decide⟩
theorem bill42 : bill use42 199 42 ≤ 1/2^183 :=
  checked use42 199 (k := 193) (by decide +kernel)

def use43 : Rate := ⟨12631,by decide,by decide⟩
theorem bill43 : bill use43 189 43 ≤ 1/2^173 :=
  checked use43 189 (k := 183) (by decide +kernel)

def use44 : Rate := ⟨12324,by decide,by decide⟩
theorem bill44 : bill use44 180 44 ≤ 1/2^163 :=
  checked use44 180 (k := 173) (by decide +kernel)

def use45 : Rate := ⟨12029,by decide,by decide⟩
theorem bill45 : bill use45 171 45 ≤ 1/2^155 :=
  checked use45 171 (k := 165) (by decide +kernel)

def use46 : Rate := ⟨11746,by decide,by decide⟩
theorem bill46 : bill use46 163 46 ≤ 1/2^146 :=
  checked use46 163 (k := 156) (by decide +kernel)

def use47 : Rate := ⟨11473,by decide,by decide⟩
theorem bill47 : bill use47 155 47 ≤ 1/2^139 :=
  checked use47 155 (k := 149) (by decide +kernel)

def use48 : Rate := ⟨11209,by decide,by decide⟩
theorem bill48 : bill use48 148 48 ≤ 1/2^132 :=
  checked use48 148 (k := 142) (by decide +kernel)

def use50 : Rate := ⟨10709,by decide,by decide⟩
theorem bill50 : bill use50 135 50 ≤ 1/2^119 :=
  checked use50 135 (k := 129) (by decide +kernel)

def use52 : Rate := ⟨10244,by decide,by decide⟩
theorem bill52 : bill use52 124 52 ≤ 1/2^107 :=
  checked use52 124 (k := 117) (by decide +kernel)

def use55 : Rate := ⟨9604,by decide,by decide⟩
theorem bill55 : bill use55 109 55 ≤ 1/2^92 :=
  checked use55 109 (k := 102) (by decide +kernel)

def use60 : Rate := ⟨8666,by decide,by decide⟩
theorem bill60 : bill use60 89 60 ≤ 1/2^72 :=
  checked use60 89 (k := 82) (by decide +kernel)

def use64 : Rate := ⟨8012,by decide,by decide⟩
theorem bill64 : bill use64 77 64 ≤ 1/2^60 :=
  checked use64 77 (k := 70) (by decide +kernel)

def use66 : Rate := ⟨7713,by decide,by decide⟩
theorem bill66 : bill use66 72 66 ≤ 1/2^54 :=
  checked use66 72 (k := 64) (by decide +kernel)

def use67 : Rate := ⟨7570,by decide,by decide⟩
theorem bill67 : bill use67 69 67 ≤ 1/2^52 :=
  checked use67 69 (k := 62) (by decide +kernel)

def use68 : Rate := ⟨7430,by decide,by decide⟩
theorem bill68 : bill use68 67 68 ≤ 1/2^50 :=
  checked use68 67 (k := 60) (by decide +kernel)

def use69 : Rate := ⟨7295,by decide,by decide⟩
theorem bill69 : bill use69 65 69 ≤ 1/2^47 :=
  checked use69 65 (k := 57) (by decide +kernel)

def use70 : Rate := ⟨7162,by decide,by decide⟩
theorem bill70 : bill use70 63 70 ≤ 1/2^45 :=
  checked use70 63 (k := 55) (by decide +kernel)

def use71 : Rate := ⟨7035,by decide,by decide⟩
theorem bill71 : bill use71 61 71 ≤ 1/2^43 :=
  checked use71 61 (k := 53) (by decide +kernel)

def use72 : Rate := ⟨6908,by decide,by decide⟩
theorem bill72 : bill use72 59 72 ≤ 1/2^41 :=
  checked use72 59 (k := 51) (by decide +kernel)
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
