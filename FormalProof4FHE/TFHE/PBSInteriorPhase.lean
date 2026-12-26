module
public import FormalProof4FHE.TFHE.PBSInteriorReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω] (s : Setup stock)
  {m : NoiseModel stock (Precise.units s) μ}

/-- The rotation phase follows one of the two encodings, including
when this particular state arose outside a lookup window. -/
theorem near_bit (d : ℕ) {z : ℤ} (l : Lookup m (fun _ => z) positive)
    (hp : valid stock = true) (x : Ω)
    (hr : |m.br.partialSum (brTerms stock) x + ∑ i, Projected.projection m.rotation i x| < Precise.residual s d) :
    ∃ i, Within (l.word x).val (encodeWord i) (1/(d:ℝ)) := by
  have ho : |m.outputError x| < 1/(d:ℝ) := by
    have h1 := rotation_remainder (m.rotation x)
    rw [Fintype.sum_prod_type] at h1
    change |rotationError (m.rotation x) - ∑ i, Projected.projection m.rotation i x| ≤ _ at h1
    have h2 := abs_add_le (m.br.partialSum (brTerms stock) x + ∑ i, Projected.projection m.rotation i x)
      (rotationError (m.rotation x) - ∑ i, Projected.projection m.rotation i x)
    rw [add_assoc,← add_sub_assoc,add_comm _ (rotationError _),add_sub_cancel_right] at h2
    unfold Precise.residual at hr
    unfold NoiseModel.outputError
    linarith only [hr,h1,h2]
  obtain ⟨k,hk⟩ := (l.br x).finish (valid_precisions hp).2
  let bit := readBit positive (m.addr x).index
  refine ⟨bit,?_⟩
  change encode bit + m.outputError x =
    ((l.word x).val : ℝ) / 2^32 + k at hk
  rw [show encode bit = (encodeWord bit:ℝ)/2^32 by
    cases bit <;> norm_num [encodeWord,encode]] at hk
  refine ⟨(l.word x).val - encodeWord bit + k*2^32, ?_, ?_⟩
  · dsimp [bit]; rw [Int.ModEq]; omega
  · push_cast
    convert ho using 2
    linarith only [hk]
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
