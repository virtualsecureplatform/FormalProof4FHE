module
public import FormalProof4FHE.TFHE.PBSGroupedFirst
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096
variable {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Nonempty α]
  (v : Exposure.Trace ρ) (a b : ℕ) (F : RingTape → α → Space)
  (s w : Finset Op)

/-- All earlier subsets are tested before exposing the next
vertex. The inner estimate then involves a single difference. -/
theorem neighbor (hs : orderedEdges s) (hl : lastAt s a) (hb : witnessAt s a b)
    (hv : Available v b) (hf : Light F) {h : ℕ} (hc : w.card ≤ 2*h) :
    (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧
      applied s a (v.get R z) (F R u) ∈ targets w (v.get R z))) ≤ 2^h/2^648 := by
  obtain ⟨β,_,_,G,hg⟩ := hv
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
  refine (first v a b F s w hb.1.2).trans ?_
  rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm h,←mul_one_div (2^(2*h):ℝ)]
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc) ?_
    (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
    (by positivity)
  refine le_trans ?_ (inner v b F Q G hf hg hq hr)
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
    Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun u' _ => monoFlag ?_
  rintro ⟨hw,he⟩
  refine ⟨hw,?_⟩
  rw [split_at s a b hb,split_at s a b hb] at he
  unfold Q rest
  rw [sub_add_sub_comm,he,sub_self]
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
