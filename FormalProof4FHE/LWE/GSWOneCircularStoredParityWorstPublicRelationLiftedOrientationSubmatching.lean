import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationCancellation

/-! # Restricting a large matching to the number of independent bits needed for LWE -/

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
open Sum (inl inr)

variable {r : ℕ} (p : Pairs n m) (e : Fin r ⊕ Fin (m-r) ≃ Fin m)
def restrictPairs : Pairs n r where
  atBit i := p.atBit (e (inl i))
  unique := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have he := p.unique (a₁ := (e (inl i),b)) (a₂ := (e (inl j),c)) h
    simpa using he

theorem free_tail (j : Fin (n-m-m)) : p.Free (p.pos (inr (inr j))) := by
  intro i b
  cases b
  · rw [← p.left]; simp
  rw [← p.right]; simp

theorem sub_fill (x : Bits (n-m-m)) (y : Bits (m-r)) :
    ∃ z, ∀ a, p.fill x (Restriction.join e Bool (a,y)) =
      (p.restrictPairs e).fill z a := by
  let q := p.restrictPairs e
  let v (a : Bits r) := p.fill x (Restriction.join e Bool (a,y))
  let o : Bits r := fun _ ↦ false
  have he (a : Bits r) (j : Fin n) (hj : q.Free j) : v a j = v o j := by
    obtain ⟨u,rfl⟩ := p.pos.surjective j
    have hbit (l : Fin m) (b : Bool) (hb : q.Free (p.atBit l b)) :
        v a (p.atBit l b) = v o (p.atBit l b) := by
      obtain ⟨l,rfl⟩ := e.surjective l
      cases l with
      | inl i => exact (hb i b rfl).elim
      | inr i =>
        have hc := (p.chart_fill (fun _ ↦ false) x).1
        simp [v,hc,Restriction.join]
    rcases u with l|l|l
    · rw [p.left] at hj ⊢; exact hbit _ _ hj
    · rw [p.right] at hj ⊢; exact hbit _ _ hj
    exact (p.chart_fill _ x).2 _ _ (p.free_tail _)
  refine ⟨fun j ↦ v o (q.pos (inr (inr j))),fun a ↦ ?_⟩
  funext j
  obtain ⟨l,rfl⟩ := q.pos.surjective j
  have hp := (p.chart_fill (fun _ ↦ false) x).1
  have hq := (q.chart_fill o (fun j ↦ v o (q.pos (inr (inr j))))).1
  rcases l with l|l|l
  · rw [q.left,hq]
    change p.fill x _ (p.atBit (e (inl l)) false) = _
    rw [hp]
    simp [Restriction.join]
  · rw [q.right,hq]
    change p.fill x _ (p.atBit (e (inl l)) true) = _
    rw [hp]
    simp [Restriction.join]
  change v a _ = q.fill _ _ _
  rw [he a _ (q.free_tail _)]
  simp [fill,assemble,axes,Restriction.join]

theorem large (hr : r ≤ m) (f : Bits n → ℝ) (δ : ℝ)
    (h : ∀ q : Pairs n r, ∀ z, (𝔼 a, f (q.fill z a)) ≤ δ) (x : Bits (n-m-m)) :
    (𝔼 b, f (p.fill x b)) ≤ δ := by
  let E : Fin r ⊕ Fin (m-r) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  rw [← Fintype.expect_equiv (Restriction.join E Bool)
    (fun z ↦ f (p.fill x (Restriction.join E Bool z))) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro y _
  obtain ⟨z,hz⟩ := p.sub_fill E x y
  simp_rw [hz]
  exact h _ _

end Pairs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
