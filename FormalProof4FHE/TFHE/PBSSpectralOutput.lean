module
public import FormalProof4FHE.TFHE.PBSSpectralPhase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
def residual (s : Setup stock) (d : ℕ) : ℝ := 1/(d:ℝ) - cap s / 2^32

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω] (s : Setup stock) {m : NoiseModel stock (Precise.units s) μ}
theorem output_at (d : ℕ) {z : ℤ} (a b : Bool) (l : Lookup m (fun _ => z) positive)
    (hp : valid stock = true) (x : Ω)
    (hn : Near a b (m.addr x).index)
    (hs : |∑ i, ((m.rotation x).backend i:ℝ)| ≤ cap s)
    (hr : |m.br.partialSum (brTerms stock) x + ∑ i, Projected.projection m.rotation i x| < residual s d) :
    Within (l.word x).val (encodeWord (Gate.nand.truth a b)) (1/(d:ℝ)) := by
  have ho : |m.outputError x| < 1/(d:ℝ) := by
    have h1 := residual_bound s (m.rotation x) hs
    rw [Fintype.sum_prod_type] at h1
    change |rotationError (m.rotation x) - ∑ i, Projected.projection m.rotation i x| ≤ _ at h1
    have h2 := abs_add_le (m.br.partialSum (brTerms stock) x + ∑ i, Projected.projection m.rotation i x)
      (rotationError (m.rotation x) - ∑ i, Projected.projection m.rotation i x)
    rw [add_assoc,← add_sub_assoc,add_comm _ (rotationError _),add_sub_cancel_right] at h2
    unfold residual at hr
    unfold NoiseModel.outputError
    linarith only [hr,h1,h2]
  obtain ⟨z,hz⟩ := hn
  have hv : readBit positive (m.addr x).index = Gate.nand.truth a b := by
    rw [← readBit_periodic positive _ z]
    exact Gate.nand.window a b _ hz
  obtain ⟨k,hk⟩ := (l.br x).finish (valid_precisions hp).2
  let bit := Gate.nand.truth a b
  change encode (readBit positive (m.addr x).index) + m.outputError x =
    ((l.word x).val : ℝ) / 2^32 + k at hk
  rw [hv, show encode bit = (encodeWord bit:ℝ)/2^32 by
    cases bit <;> norm_num [encodeWord,encode]] at hk
  refine ⟨(l.word x).val - encodeWord bit + k*2^32, ?_, ?_⟩
  · dsimp [bit]; rw [Int.ModEq]; omega
  · push_cast
    convert ho using 2
    linarith only [hk]
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
