import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationActive

/-! # Coordinates for all disjoint pairs, with independent exterior bits -/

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

open Sum (inl inr)
namespace Pairs
variable (p : Pairs n m)
local notation "X" => Fin (n-m-m)
local notation "I" => Fin m ⊕ (Fin m ⊕ Fin (n-m-m))

include p in
theorem room : m + m ≤ n := by
  have h := Fintype.card_le_of_injective _ p.unique
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  omega

def place (x : Fin m × Bool) : I :=
  if x.2 then inr (inl x.1) else inl x.1

theorem placed : ∃ e : (I) ≃ Fin n, ∀ l b, e (place (n := n) (l,b)) = p.atBit l b := by
  have h := room p
  let e : (I) ≃ Fin n := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))
  have hi : Function.Injective (place (n := n) (m := m)) := by
    rintro ⟨i,b⟩ ⟨j,c⟩
    cases b <;> cases c <;> simp [place]
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair _ _ (e.injective.comp hi) p.unique
  exact ⟨e.trans π,fun l b ↦ hπ (l,b)⟩

noncomputable def pos := p.placed.choose

theorem left (l : Fin m) : p.pos (inl l) = p.atBit l false :=
  p.placed.choose_spec l false

theorem right (l : Fin m) : p.pos (inr (inl l)) = p.atBit l true :=
  p.placed.choose_spec l true

def extIndex (p : Pairs n m) : Fin m ⊕ X ≃ Fin (n-m) :=
  finSumFinEquiv.trans (finCongr (by have := p.room; omega))

noncomputable def axes : Fin m ⊕ Fin (n-m) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) p.extIndex.symm).trans p.pos

noncomputable def assemble : Bits m × (Bits m × Bits (n-m-m)) ≃ Bits n :=
  (Equiv.prodCongr (Equiv.refl _) (Restriction.join p.extIndex Bool)).trans
    (Restriction.join p.axes Bool)

noncomputable def fill (x : X → Bool) (a : Bits m) :=
  p.assemble (a,(fun i ↦ !(a i),x))

theorem coords (a c : Bits m) (x : X → Bool) (l : Fin m) :
    p.assemble (a,c,x) (p.atBit l false) = a l ∧
    p.assemble (a,c,x) (p.atBit l true) = c l := by
  rw [← p.left,← p.right]
  simp [assemble,axes,Restriction.join]

theorem chart_fill (a : Bits m) (x : X → Bool) :
    p.Chart (p.fill x a) (p.fill x) := by
  constructor
  · intro b l t
    cases t <;> simp [fill,(p.coords _ _ _ _).1,(p.coords _ _ _ _).2]
  intro b j hj
  obtain ⟨l,rfl⟩ := p.pos.surjective j
  rcases l with l|l|l
  · exact (hj l false (p.left _)).elim
  · exact (hj l true (p.right _)).elim
  simp [fill,assemble,axes,Restriction.join]

end Pairs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
