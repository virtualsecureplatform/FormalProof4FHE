module
public import FormalProof4FHE.TFHE.PBSEdgeBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
set_option maxRecDepth 5000
variable (s : Setup stock) (t : Twiddles) (R : RingTape) (c : ℤ)
  (x : Tape stock) (hx : x none = 0)

/-- Replay a single rotation with its actual ring table and an arbitrary
fixed address source. The prescribed cell and angles will be supplied by
the existing pilot construction. -/
def replay := (withRing s R).run (backend t (withRing s R)) c
  positive (Native.fixedInput admissible) admissible (Precise.bounded _ t)

include hx
theorem sum_eq :
    (replay s t R c).noise.br.partialSum (brTerms stock) x =
      brValue (Coupled.attempt s t c positive (keyErrors (raw x))) R x := by
  rw [raw_eq x hx]
  change (0:ℝ) + _ = _
  rw [zero_add]
  rfl

theorem score_general {U : ℕ} (h : Bounded (withRing s R) (backend t (withRing s R)) U) :
    Direct.score (Coupled.attempt s t c positive (keyErrors (raw x))) R =
      ∑ i, Projected.projection ((withRing s R).run (backend t (withRing s R)) c
        positive (Native.fixedInput admissible) admissible h).noise.rotation i x := by
  unfold Direct.score Coupled.attempt
  rw [raw_eq x hx]
  rfl

theorem score_eq :
    Direct.score (Coupled.attempt s t c positive (keyErrors (raw x))) R =
      ∑ i, Projected.projection (replay s t R c).noise.rotation i x :=
  score_general s t R c x hx (Precise.bounded _ t)

theorem word_eq :
    readPhase s (extractCipher
      ((Coupled.attempt s t c positive (keyErrors (raw x))).state R stock.n)) =
      ((replay s t R c).toLookup admissible).word x := by
  rw [raw_eq x hx,read_extract]
  rfl
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
