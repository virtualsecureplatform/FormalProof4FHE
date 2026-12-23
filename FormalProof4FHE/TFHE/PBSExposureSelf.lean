module
public import FormalProof4FHE.TFHE.PBSExposureTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Exposure
open Double Triple.Dormant Fiber Smooth Rectangle
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Trace ρ) (a : ℕ)

/-- A loop at the latest vertex can be isolated even if the target
uses the entire earlier history and the same ring table. -/
theorem loop (ha : Available v a) (m : RingTape → ρ → Marks)
    (hm : ∀ R z z', (∀ j < a, v.get R z j = v.get R z' j) → m R z = m R z') :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧
      label (v.get R z a) (v.get R z a) = m R z)) ≤ 1/2^637 := by
  obtain ⟨α,_,_,F,hf⟩ := ha
  refine charge v a F hf (fun R z x => label x x = m R z)
    (fun R z z' x he h => h.trans (hm R z z' he)) ?_
  intro i
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro z _
  refine le_trans ?_ ((loop_fixed (F i) (hf.1 i) (fun R => m R z)).trans (by norm_num))
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => monoFlag fun h => h.2
end Circuit.Exposure
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
