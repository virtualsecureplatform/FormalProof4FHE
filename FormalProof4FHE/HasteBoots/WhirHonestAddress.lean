module
public import FormalProof4FHE.HasteBoots.WhirHonestRegisteredPlan

@[expose] public section
/-! Updating a terminal challenge changes the matrix coefficients but
preserves the Boolean row and lane address of every source cell. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAddress
open NativeFields (Goldilocks)
open PackedSumcheckSubclaim (Query)
open MatrixFold (Cube)
open WhirLiftPhysical (split)
open WhirJointSource (offset)
open WhirPulled (Lane)
noncomputable section

variable {p n : ℕ}

private theorem cons {a b : ℕ} {x : Cube a} {y : Cube b} (bit : Bool)
    (size : a = b) (same : HEq x y) : HEq (bit,x) (bit,y) := by
  subst b
  rw [eq_of_heq same]

private theorem cell (q t : Query Goldilocks (4+p) n) (u : Cube n) :
    HEq (q.cubeEquiv u) (t.cubeEquiv u) := by
  induction q with
  | nil => cases t; rfl
  | cons a q ih =>
    cases t with
    | cons b t =>
      rcases u with ⟨bit,x⟩
      exact cons bit (q.length_toList.trans t.length_toList.symm) (ih t x)

theorem address (q t : Query Goldilocks (4+p) n) (u : Cube n) (depth : ℕ) :
    HEq (split (p := p) depth q.toList (q.cubeEquiv u)).1
      (split (p := p) depth t.toList (t.cubeEquiv u)).1 ∧
    HEq (split (p := p) depth q.toList (q.cubeEquiv u)).2
      (split (p := p) depth t.toList (t.cubeEquiv u)).2 := by
  induction q generalizing depth with
  | nil => cases t; cases depth <;> exact ⟨HEq.rfl,HEq.rfl⟩
  | cons a q ih =>
    cases t with
    | cons b t =>
      cases depth with
      | zero => exact ⟨cell _ _ u,HEq.rfl⟩
      | succ d =>
        rcases u with ⟨bit,x⟩
        obtain ⟨hi,lo⟩ := ih t x d
        exact ⟨hi,cons bit (by simp only [List.length_take,Query.length_toList]) lo⟩

theorem lane {a b : ℕ} {x : Cube a} {y : Cube b} (size : a = b) (same : HEq x y)
    (h : 2^a * (4+p) ≤ 2^18) (k : 2^b * (4+p) ≤ 2^18) (i : Lane p) :
    offset h x i = offset k y i := by
  subst b
  rw [eq_of_heq same]

def move {a b : ℕ} (size : a = b) (x : Cube a) : Cube b := size ▸ x

theorem moved {a b : ℕ} {x : Cube a} {y : Cube b} (size : a = b) (same : HEq x y) :
    move size x = y := by
  subst b
  exact eq_of_heq same

end
end FormalProof4FHE.HasteBoots.WhirHonestAddress
