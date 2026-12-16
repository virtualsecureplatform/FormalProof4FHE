module
public import FormalProof4FHE.HasteBoots.WhirHonestLocalScope

@[expose] public section
/-! Encode a restricted oracle reply by the residual program it selects. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBranchCode
open InputIndexedOracle
open scoped Classical
noncomputable section

variable {n : ℕ} {A : Type} (f : (Fin n → Byte) → A)

def width := Fintype.card (Set.range f)

private def index (y : Fin n → Byte) :=
  Fintype.equivFin (Set.range f) ⟨f y,y,rfl⟩

def representative (z : Fin (width f)) : Fin n → Byte :=
  Classical.choose (((Fintype.equivFin (Set.range f)).symm z).property)

def decode (j : ℕ) : Fin n → Byte :=
  if h : j % width f < width f then
    representative f ⟨j % width f,h⟩
  else fun _ => 0

theorem encode (y : Fin n → Byte) (i t : ℕ) (lt : i < t) :
    ∃ j < width f * t, f (decode f j) = f y ∧ j / width f = i := by
  let a := index f y
  have ha : a.val < width f := a.isLt
  have hp : 0 < width f := Nat.zero_lt_of_lt ha
  let j := a.val + width f * i
  have hm : j % width f = a.val := by simp [j,Nat.mod_eq_of_lt ha]
  refine ⟨j,?_,?_,?_⟩
  · exact lt_of_lt_of_le (Nat.add_lt_add_right ha (width f * i))
      (by rw [Nat.add_comm,← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt)
  · unfold decode
    have hj : j % width f < width f := hm.symm ▸ ha
    rw [dite_eq_left hj,show (⟨j % width f,hj⟩ : Fin (width f)) = a from Fin.ext hm]
    change f (Classical.choose ((Fintype.equivFin (Set.range f)).symm a).property) = _
    have e : (Fintype.equivFin (Set.range f)).symm a = ⟨f y,y,rfl⟩ := by simp [a,index]
    exact (Classical.choose_spec ((Fintype.equivFin (Set.range f)).symm a).property).trans
      (congrArg Subtype.val e)
  · simp [j,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt ha]

theorem width_le : width f ≤ 256^n := by
  have h := Fintype.card_le_of_surjective (Set.rangeFactorization f)
    Set.rangeFactorization_surjective
  simpa [width,Byte] using h

theorem factor {B : Type} [Fintype B] (g : (Fin n → Byte) → B) (k : B → A)
    (eq : ∀ y, f y = k (g y)) : width f ≤ Fintype.card B := by
  have sub : Set.range f ⊆ Set.range k := by
    rintro _ ⟨y,rfl⟩
    exact ⟨g y,(eq y).symm⟩
  exact (Fintype.card_le_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)).trans
    (Fintype.card_le_of_surjective (Set.rangeFactorization k)
      Set.rangeFactorization_surjective)

end
end FormalProof4FHE.HasteBoots.WhirHonestBranchCode
