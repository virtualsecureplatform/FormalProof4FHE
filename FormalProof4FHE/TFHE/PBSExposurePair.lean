module
public import FormalProof4FHE.TFHE.PBSExposureMiddle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Exposure
open Double Triple.Dormant Fiber Smooth Rectangle
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Trace ρ) (a b : ℕ)
  (P : RingTape → ρ → Space → Prop) (Q : RingTape → ρ → Space → Space → Space → Prop)

set_option exponentiation.threshold 4096
/-- Only two exposures are needed, even for a large history. The first
difference discards all terms independent of the latest vertex. The
second difference discards all terms independent of its latest neighbor. -/
theorem two (hab : b < a) (ha : Available v a) (hb : Available v b)
    (hp : ∀ R z z' x, (∀ j < a, v.get R z j = v.get R z' j) → P R z x → P R z' x)
    (hd : ∀ R z x x', P R z x → P R z x' → Q R z x x' (v.get R z b))
    (hq : ∀ R z z' x x' y, (∀ j < b, v.get R z j = v.get R z' j) →
      Q R z x x' y → Q R z' x x' y)
    (hr : ∀ R z x x' y y', Q R z x x' y → Q R z x x' y' → rect x x' y y') :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ P R z (v.get R z a))) ≤ 1/2^637 := by
  obtain ⟨α,_,_,F,hf⟩ := ha
  obtain ⟨β,_,_,G,hg⟩ := hb
  refine charge v a F hf P hp ?_
  intro i
  apply le_of_sq_le_sq _ (by positivity)
  exact (first v a b (F i) P Q hab hd).trans
    ((inner v b (F i) Q G (hf.1 i) hg hq hr).trans (by norm_num))
end Circuit.Exposure
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
