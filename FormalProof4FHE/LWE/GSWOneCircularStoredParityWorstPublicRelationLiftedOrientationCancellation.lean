import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationAxes

/-! # The probability of unequal pairs cancels the size of the difference expansion -/

open scoped BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open Tangent.Clique.Direct.Reorder.Block.PairOrder (pin pin_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
variable {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)
open Prediction
variable {m : ℕ}
local notation "V" => Bits n
local notation "T" => Bits n → Bits n → ℝ

namespace Pairs
variable (p : Pairs n m)
local notation "X" => Fin (n-m-m)
variable (f h : Bits n → Bits n → ℝ) (hf : p.Controls h f)

theorem split_mean (g : V → ℝ) :
    (𝔼 s, g s) = 𝔼 a, 𝔼 x, 𝔼 c, g (p.assemble (a,c,x)) := by
  rw [← Fintype.expect_equiv p.assemble (fun t ↦ g (p.assemble t)) g (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro a _
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]

include hf in
theorem inactive (a c : Bits m) (x : X → Bool) (t : V) (hc : c ≠ fun i ↦ !(a i)) :
    f (p.assemble (a,c,x)) t = 0 := by
  by_contra he
  apply hc
  funext i
  have hi := (hf _ _ he).1 i
  rw [(p.coords a c x i).1,(p.coords a c x i).2] at hi
  cases h₁ : c i <;> cases h₂ : a i <;> simp [h₁,h₂] at hi ⊢

include hf in
theorem cancellation (a : Bits m) (x : X → Bool) (σ : G) :
    (𝔼 c, |f (p.assemble (a,c,x)) (p.assemble (a,c,x) ∘ σ)|) ≤
      𝔼 b, |h (p.fill x b) (p.fill x a ∘ σ)| := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_eq_single (fun i ↦ !(a i))]
  · by_cases he : f (p.fill x a) (p.fill x a ∘ σ) = 0
    · change |f (p.fill x a) (p.fill x a ∘ σ)| ≤ _
      rw [he,abs_zero]
      exact Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    exact (hf _ _ he).2 _ (p.chart_fill a x)
  · intro c _ hc
    rw [inactive p f h hf a c x _ hc,abs_zero]
  simp

include hf in
theorem mean_bound (σ : G) :
    |signedMean f σ| ≤ 𝔼 a, 𝔼 x, 𝔼 b, |h (p.fill x b) (p.fill x a ∘ σ)| := by
  unfold signedMean
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [p.split_mean]
  exact Finset.expect_le_expect fun a _ ↦ Finset.expect_le_expect fun x _ ↦
    cancellation p f h hf a x σ

theorem iterate (r : ℕ) (u : List (Fin n)) (hu : ∀ i, i ∉ u → p.Free i)
    (hctrl : p.Controls h f) (δ : ℝ)
    (ha : ∀ q : Pairs n (m+r), ∀ x t, (𝔼 b, |h (q.fill x b) t|) ≤ δ) :
    Mixed r u (signedMean f) δ := by
  induction r generalizing m f u with
  | zero =>
    rw [Mixed]
    intro σ
    refine (mean_bound p f h hctrl σ).trans ?_
    exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦
      Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ha p _ _
  | succ r ih =>
    rw [Mixed]
    intro i j hi hj hij
    rw [move]
    let q := p.push i j (hu i hi) (hu j hj) hij
    have hq (x) (hx : x ∉ i :: j :: u) : q.Free x := by
      simp only [List.mem_cons,not_or] at hx
      exact free_push p i j _ _ hij _ (hu x hx.2.2) hx.1 hx.2.1
    apply ih q _ _ hq (advance p i j _ _ hij h f hctrl)
    rw [show m+1+r = m+r.succ by omega]
    exact ha

theorem high_order (r : ℕ) (δ : ℝ)
    (ha : ∀ q : Pairs n r, ∀ x t, (𝔼 b, |h (q.fill x b) t|) ≤ δ) :
    Mixed r [] (signedMean h) δ := by
  apply iterate (empty n) h h r [] (fun _ _ l ↦ Fin.elim0 l) (start h)
  rw [zero_add]
  exact ha

end Pairs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
