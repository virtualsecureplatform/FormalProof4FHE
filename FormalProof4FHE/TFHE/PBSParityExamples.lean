module
public import FormalProof4FHE.TFHE.PBSParityTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

theorem linked42 (hl : Fiber.linked os) (hn : os.length ≤ 4379) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      os.length * (1/2^190) :=
  each t 42 bits rows os Hybrid.budget42 fits42 hl hn

theorem linked44 (hl : Fiber.linked os) (hn : os.length ≤ 4409) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤
      os.length * (1/2^184) :=
  each t 44 bits rows os Hybrid.budget44 fits44 hl hn

theorem linked46 (hl : Fiber.linked os) (hn : os.length ≤ 4501) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 46 os)) ≤
      os.length * (1/2^165) :=
  each t 46 bits rows os Hybrid.budget46 fits46 hl hn

theorem linked48 (hl : Fiber.linked os) (hn : os.length ≤ 4583) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^148) :=
  each t 48 bits rows os Hybrid.budget48 fits48 hl hn

theorem linked55 (hl : Fiber.linked os) (hn : os.length ≤ 4804) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 55 os)) ≤
      os.length * (1/2^102) :=
  each t 55 bits rows os Hybrid.budget55 fits55 hl hn

theorem linked69 (hl : Fiber.linked os) (hn : os.length ≤ 5060) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 69 os)) ≤
      os.length * (1/2^49) :=
  each t 69 bits rows os Hybrid.budget69 fits69 hl hn

theorem linked72 (hl : Fiber.linked os) (hn : os.length ≤ 5093) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 os)) ≤
      os.length * (1/2^42) :=
  each t 72 bits rows os Hybrid.budget72 fits72 hl hn
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
