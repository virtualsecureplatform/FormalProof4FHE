module
public import FormalProof4FHE.TFHE.PBSVerifiedScore
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Verified
open Double Triple.Dormant Fiber Slide

open Circuit.Radius (missed base)
open Branch (atGate measured gap novel split_gate priced)
set_option exponentiation.threshold 8192
variable {n d k c a : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

abbrev cost66 (n : ℕ) := Pivot.score n 735 707
abbrev accepts (n : ℕ) (os : List Op) := Route.accepts (cost66 n) 959 os

theorem local66 (os : List Op) (o : Op) (h : cost66 n os o ≤ 959) :
    (stockLaw rows (n+1)).real (Set.ofPred (FourStep.miss 66 bits t os o)) ≤ 1/2^40 :=
  renewal bits rows t (cost66 n) (Pivot.scored Tilt.check66) _ _ h

theorem outputs66 (os : List Op) (h : accepts n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤ os.length * (1/2^40) :=
  outputs bits rows t (by decide) (by decide) Tilt.check66 _ (Pivot.scored Tilt.check66)
    959 le_rfl os h

theorem shared66 (os : List Op) (h : accepts n (Cone.distinct n os)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤
      (Cone.distinct n os).length * (1/2^40) :=
  share bits rows t (by decide) (by decide) Tilt.check66 _ (Pivot.scored Tilt.check66)
    959 le_rfl os h

theorem cones66 (os : List Op) (h : Pivot.cones n os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤ os.length * (1/2^40) :=
  outputs bits rows t (by decide) (by decide) Tilt.check66 _ (Pivot.scored Tilt.check66)
    933 (by decide) os (Pivot.from_cones os h)

theorem starts66 (os : List Op) (h : Branch.start n os) (hn : os.length ≤ 4211) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤ os.length * (1/2^40) :=
  outputs bits rows t (by decide) (by decide) Tilt.check66 _ (Pivot.scored Tilt.check66)
    933 (by decide) os (Pivot.starts os h hn)

theorem arbitrary66 (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 66 os)) ≤
      price (cost66 n) 735 os +
        (stockLaw rows (n+1)).real (Set.ofPred (residual bits t (cost66 n) 66 os)) :=
  (measureReal_mono fun v hv => Tilt.missed bits t (by decide) os v hv).trans
    (arbitrary bits rows t _ (by decide) (by decide) Tilt.check66 (Pivot.scored Tilt.check66) os)
end Circuit.Verified
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
