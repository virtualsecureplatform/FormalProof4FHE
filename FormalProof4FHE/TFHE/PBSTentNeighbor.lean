module
public import FormalProof4FHE.TFHE.PBSTentPower
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (targets)
set_option exponentiation.threshold 4096
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Nonempty α]
  (v : Exposure.Trace ρ) (a b i : ℕ) (F : RingTape → α → Space)
  (s w : Finset Op)

/-- All earlier subsets are tested before exposing the next
vertex. The inner estimate then involves a single difference. -/
theorem neighbor (hs : orderedEdges s) (hl : lastAt s a) (hb : witnessAt s a b)
    (hv : Available v b) (hf : Light F) {h : ℕ} (hc : w.card + i + 2*h ≤ 2183) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ ¬thick v b i R (v.get R z b) ∧
      applied s a (v.get R z) (F R u) ∈ targets w (v.get R z))) ≤ 1/2^h := by
  let Q := fun R z x x' y => label x y - label x' y + rest s a b (v.get R z) x x' = 0
  have hq : ∀ R z z' x x' y, (∀ j < b, v.get R z j = v.get R z' j) →
      Q R z x x' y → Q R z' x x' y := by
    intro R z z' x x' y he h
    unfold Q at h ⊢
    rwa [← stable_rest s a b hs hl hb _ _ he]
  have hr : ∀ R z x x' y y', Q R z x x' y → Q R z x x' y' → rect x x' y y' := by
    intro R z x x' y y' h₁ h₂
    unfold Q at h₁ h₂
    unfold rect
    have he := congrArg₂ (· - ·) h₁ h₂
    rw [add_sub_add_right_eq_sub,sub_self] at he
    refine Eq.trans ?_ he
    abel
  apply le_of_sq_le_sq _ (by positivity)
  refine (clip_first v a b i F s w hb.1.2).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 2^w.card))
    (square_price hc)
  refine le_trans ?_ (inner v b i F Q hf hv hq hr)
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
    Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun u' _ => monoFlag ?_
  rintro ⟨hw,hn,he⟩
  refine ⟨hw,hn,?_⟩
  rw [split_at s a b hb,split_at s a b hb] at he
  unfold Q rest
  rw [sub_add_sub_comm,he,sub_self]
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
