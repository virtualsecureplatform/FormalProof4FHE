import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationHighMixed

/-! # Extending the free secret by additional exterior coordinates -/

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
variable {u : ℕ} (p : Pairs n m)

def front (lo : m ≤ u) : Fin m ⊕ Fin (u-m) ≃ Fin u :=
  finSumFinEquiv.trans (finCongr (by omega))

def back (hi : m+u ≤ n) : Fin m ⊕ Fin (n-u-m) ≃ Fin (n-u) :=
  finSumFinEquiv.trans (finCongr (by omega))

def tailSplit (lo : m ≤ u) (hi : m+u ≤ n) :
    Fin (u-m) ⊕ Fin (n-u-m) ≃ Fin (n-m-m) :=
  finSumFinEquiv.trans (finCongr (by omega))

noncomputable def wider (lo : m ≤ u) (hi : m+u ≤ n) : Fin u ⊕ Fin (n-u) ≃ Fin n :=
  (Equiv.sumCongr (front lo).symm (back hi).symm).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
          ((Equiv.sumAssoc _ _ _).trans
            (Equiv.sumCongr (Equiv.refl _) (tailSplit lo hi)))))).trans p.pos))

def extra (lo : m ≤ u) (hi : m+u ≤ n) (x : Bits (n-m-m)) : Bits (u-m) :=
  fun j ↦ x (tailSplit lo hi (inl j))

def track (lo : m ≤ u) (hi : m+u ≤ n) (j : Fin (n-u)) :=
  Sum.elim (fun i ↦ some (front lo (inl i))) (fun _ ↦ none) ((back hi).symm j)

def constants (lo : m ≤ u) (hi : m+u ≤ n) (x : Bits (n-m-m)) (j : Fin (n-u)) :=
  Sum.elim (fun _ ↦ true) (fun i ↦ x (tailSplit lo hi (inr i))) ((back hi).symm j)

noncomputable def expand (lo : m ≤ u) (hi : m+u ≤ n) (x : Bits (n-m-m)) (a : Bits u) :=
  Restriction.join (p.wider lo hi) Bool
    (a,fun j ↦ constants lo hi x j ^^ (track lo hi j).elim false a)

variable (lo : m ≤ u) (hi : m+u ≤ n)

theorem expand_eq (x : Bits (n-m-m)) (a : Bits m) :
    p.expand lo hi x (Restriction.join (front lo) Bool (a,extra lo hi x)) = p.fill x a := by
  funext j
  obtain ⟨i,rfl⟩ := (p.wider lo hi).surjective j
  rcases i with i|i
  · obtain ⟨l,rfl⟩ := (front lo).surjective i
    cases l <;> simp [expand,Restriction.join,wider,fill,assemble,axes,extra]
  obtain ⟨l,rfl⟩ := (back hi).surjective i
  cases l <;> simp [expand,Restriction.join,wider,fill,assemble,axes,track,constants]

theorem padding (x : Bits (n-m-m)) (f : V → ℝ) (hf : ∀ s, 0 ≤ f s) :
    (𝔼 a, f (p.fill x a)) ≤ (2:ℝ)^(u-m) * 𝔼 a, f (p.expand lo hi x a) := by
  rw [← Fintype.expect_equiv (Restriction.join (front lo) Bool)
    (fun z ↦ f (p.expand lo hi x (Restriction.join (front lo) Bool z))) _ (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm,
    Fintype.expect_eq_sum_div_card (ι := Bits (u-m))]
  have hc : (Fintype.card (Bits (u-m)) : ℝ) = 2^(u-m) := by
    simp [Bits]
  rw [hc,mul_div_cancel₀ _ (by positivity)]
  simp_rw [← p.expand_eq lo hi x]
  exact Finset.single_le_sum (f := fun b ↦ 𝔼 a, f (p.expand lo hi x (Restriction.join (front lo) Bool (a,b))))
    (fun _ _ ↦ Finset.expect_nonneg (fun _ _ ↦ hf _))
    (Finset.mem_univ (extra lo hi x))

end Pairs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
