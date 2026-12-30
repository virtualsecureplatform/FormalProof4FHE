import FormalProof4FHE.LWE.GSWOneCircularLiveColumnsBound
import FormalProof4FHE.LWE.GSWOneCircularPublicSubsetBound

/-! # Refreshing the unseen responses through uniform exterior masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskRefresh
open OracleComp Matrix
open scoped FormalProof4FHE
open GSWSelfKey Prediction
open Finset
open Restriction (Masks)
open BlockLWE (pad)

section

variable {q d l m n : ℕ} [NeZero q]
local notation "Big" => BatchTranscript (ZMod q) n m
local notation "Outside" => Masks q l m
local notation "Inside" => Masks q d m
local notation "Body" => Fin m → ZMod q
local notation "Layout" => (Fin d ⊕ Fin l ≃ Fin n)
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Address" => Option (Fin l × Fin m)
local notation "Check" => BatchTranscript (ZMod q) d m → ProbComp Bool

/-- A common projection on all of the exterior masks. -/
def Observes (e : Layout) (P : Fin l → Fin m → Prop) (F : Test) :=
  ∀ X Y : Big, X.2 = Y.2 →
    (∀ i j, X.1 (e (.inl i)) j = Y.1 (e (.inl i)) j) →
    (∀ i j, P i j → X.1 (e (.inr i)) j = Y.1 (e (.inr i)) j) → F X = F Y

def Free (x : Bits l) (P : Fin l → Fin m → Prop) (H : Finset (Fin m)) :=
  ∀ j, j ∉ H → ∃ i, x i = true ∧ ¬ P i j

def Stable (H : Finset (Fin m)) (K : Check) :=
  ∀ (A : Inside) (y z : Body), (∀ j ∈ H, y j = z j) →
    TriangleCenter.yes (K (A,y)) = TriangleCenter.yes (K (A,z))

variable {H : Finset (Fin m)} {P : Fin l → Fin m → Prop}

omit [NeZero q] in
/-- Translate only unread exterior entries. Each column outside H
has its own position with coefficient one. -/
theorem adjust (x : Bits l) (hx : Free x P H) (y : Body) (hy : ∀ j ∈ H, y j = 0) :
    ∃ D : Outside, (∀ i j, P i j → D i j = 0) ∧ binaryEmbed x ᵥ* D = y := by
  choose a ha hu using hx
  let D : Outside := Matrix.of fun i j ↦
    if h : j ∈ H then 0 else if i = a j h then y j else 0
  refine ⟨D,?_,?_⟩
  · intro i j hp
    by_cases h : j ∈ H
    · simp [D,h]
    have he : i ≠ a j h := fun he ↦ hu j h (he ▸ hp)
    simp [D,h,he]
  funext j
  by_cases h : j ∈ H
  · simp [vecMul,dotProduct,D,h,hy j h]
  simp [vecMul,dotProduct,D,h,mul_ite,binaryEmbed,ha j h]

theorem stable (e : Layout) (x : Bits l) (hx : Free x P H)
    (F : Test) (hf : Observes e P F) : Stable H (pad e x F) := by
  intro A y z he
  obtain ⟨D,hd,hv⟩ := adjust x hx (y-z) (fun j hj ↦ sub_eq_zero.mpr (he j hj))
  unfold pad
  rw [PublicSubset.uniform,PublicSubset.uniform]
  refine Fintype.expect_equiv (Equiv.addRight D) _ _ fun B ↦ congrArg _ (hf _ _ ?_ ?_ ?_)
  · change y + binaryEmbed x ᵥ* B = z + binaryEmbed x ᵥ* (B+D)
    rw [vecMul_add,hv]
    abel
  · intro i j
    change Sum.elim A B (e.symm (e (.inl i))) j = Sum.elim A (B+D) (e.symm (e (.inl i))) j
    rw [e.symm_apply_apply]
    rfl
  · intro i j h
    change Sum.elim A B (e.symm (e (.inr i))) j = Sum.elim A (B+D) (e.symm (e (.inr i))) j
    rw [e.symm_apply_apply]
    change B i j = B i j + D i j
    rw [hd i j h,add_zero]

theorem free {X : Type} (x : Bits l) (tag : (X → Bool) → Address) (V : Finset (X → Bool)) :
    Free x (fun i j ↦ some (i,j) ∈ V.image tag) (LiveColumns.live x tag V) := by
  intro j hj
  obtain ⟨i,hi,hh⟩ := LiveColumns.pivot x tag V hj
  refine ⟨i,hi,?_⟩
  rintro he
  obtain ⟨f,hf,h⟩ := mem_image.mp he
  exact hh f hf h

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskRefresh
