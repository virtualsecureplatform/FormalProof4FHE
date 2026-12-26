module
public import FormalProof4FHE.TFHE.PBSFrontierChoices
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Frontier
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high)
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q k K b e m u g : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => expr n (o::os) 0

set_option exponentiation.threshold 8192
set_option maxRecDepth 20000

def tight (l : ℕ) : Price := ⟨1858,2244,57,l⟩

theorem plan57 : Plan 1858 2244 57 := ⟨by decide,by decide,⟨9,by decide⟩,by decide⟩

theorem price83 : (tight 5117).valid 40 (Charge.rate Compensated.at83) :=
  ⟨⟨plan57,by decide⟩,by decide +kernel⟩

theorem price84 : (tight 5116).valid 40 (Charge.rate Compensated.at84) :=
  ⟨⟨plan57,by decide⟩,by decide +kernel⟩

theorem price85 : (tight 5114).valid 40 (Charge.rate Compensated.at85) :=
  ⟨⟨plan57,by decide⟩,by decide +kernel⟩

theorem price86 : (tight 5100).valid 40 (Charge.rate Compensated.at86) :=
  ⟨⟨plan57,by decide⟩,by decide +kernel⟩

/-- The choice of schedule may differ across instructions. -/
def passes (a : Price) (n : ℕ) : List Op → Prop
  | [] => True
  | z::l => someOrder a n (z::l) ∧ passes a n l

theorem of_passes {a : Price} {c : ℚ} (h : passes a n os) (ha : a.valid u c) :
    allRead n u c os := by
  induction os with
  | nil => trivial
  | cons o os ih => exact ⟨allows ha h.1,ih h.2⟩

theorem program {a : Price} {den : ℕ} (Q : Margin.Quote den) (hd : 55 ≤ den)
    (h : passes a n os) (ha : a.valid 40 (Charge.rate Q)) :
    (P).real (Set.ofPred (Tilt.failure bits t den os)) ≤ os.length * (1/2^40) :=
  outputs bits t den rows os (Charge.quote Q hd) (of_passes os h ha)

theorem tight83 (h : passes (tight 5117) n os) :
    (P).real (Set.ofPred (Tilt.failure bits t 83 os)) ≤ os.length * (1/2^40) :=
  program bits t rows os Compensated.at83 (by decide) h price83

theorem tight84 (h : passes (tight 5116) n os) :
    (P).real (Set.ofPred (Tilt.failure bits t 84 os)) ≤ os.length * (1/2^40) :=
  program bits t rows os Compensated.at84 (by decide) h price84

theorem tight85 (h : passes (tight 5114) n os) :
    (P).real (Set.ofPred (Tilt.failure bits t 85 os)) ≤ os.length * (1/2^40) :=
  program bits t rows os Compensated.at85 (by decide) h price85

theorem tight86 (h : passes (tight 5100) n os) :
    (P).real (Set.ofPred (Tilt.failure bits t 86 os)) ≤ os.length * (1/2^40) :=
  program bits t rows os Compensated.at86 (by decide) h price86
end Circuit.Frontier
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
