module
public import FormalProof4FHE.TFHE.PBSChordComparison
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chord
open Triple.Dormant Transcript Harmonic
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool)
variable (rows : RowLaws stock) (os : List Op)
variable {p q : ℕ}
local notation "M" => List.length (Cone.distinct n os)
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))

def fits := rare t bits rows os 41 ≤ M * (1/2^41)

/-- One comparison-law test suffices for every radius in this range. -/
theorem certified (hd : 42 ≤ d) (hu : d ≤ 48) (h : fits t bits rows os) :
    F ≤ M * (1/2^40) := by
  refine (measureReal_mono (Margin.shrink bits t hd hu os)).trans
    ((compact t 48 bits rows os (downgrade 48 Hybrid.budget48 (by decide))).trans ?_)
  refine (add_le_add h le_rfl).trans_eq ?_
  ring

theorem stock42 (h : fits t bits rows os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ M * (1/2^40) :=
  certified t 42 bits rows os (by decide) (by decide) h

theorem stock44 (h : fits t bits rows os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤ M * (1/2^40) :=
  certified t 44 bits rows os (by decide) (by decide) h

theorem stock48 (h : fits t bits rows os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤ M * (1/2^40) :=
  certified t 48 bits rows os (by decide) (by decide) h

/-- The whole-record limitation applies also to this purely algebraic
test. The signed first-failure identity remains applicable. -/
theorem incompatible (hn : 8020 ≤ M) (hu : M < 2^40) : ¬ fits t bits rows os := by
  intro h
  apply LogLimit.incompatible t 48 bits rows os (downgrade 48 Hybrid.budget48 (by decide)) hn hu
  refine ((unpaid_le t 48 bits rows os).trans h).trans_eq ?_
  ring
end Circuit.Chord
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
