import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationProtect

/-! # Iterating the bound with disjoint transpositions -/

open scoped BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open Tangent.Clique.Direct.Reorder.Block.PairOrder (pin pin_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
variable {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)

def Mixed : ℕ → List (Fin n) → (G → ℝ) → ℝ → Prop
  | 0, _, F, b => ∀ σ, |F σ| ≤ b
  | r+1, u, F, b => ∀ i j, i ∉ u → j ∉ u → i ≠ j →
      Mixed r (i :: j :: u) (deltaAt F i j) b

theorem mass_delta (F : G → ℝ) (i j : Fin n) : massAbs (deltaAt F i j) ≤ 2 * massAbs F := by
  have he : (𝔼 σ : G, |F (Equiv.swap i j * σ)|) = massAbs F :=
    Fintype.expect_equiv (Equiv.mulLeft (Equiv.swap i j)) _ (fun σ ↦ |F σ|) fun _ ↦ rfl
  unfold massAbs deltaAt
  refine (Finset.expect_le_expect (fun σ _ ↦ abs_sub (F (Equiv.swap i j * σ)) (F σ))).trans ?_
  rw [Finset.expect_add_distrib,he,two_mul]
  exact le_rfl

theorem mixed_of_pointwise (r : ℕ) (u : List (Fin n)) (F : G → ℝ) (b : ℝ)
    (h : ∀ σ, |F σ| ≤ b) : Mixed r u F (2^r*b) := by
  induction r generalizing u F b with
  | zero => simpa [Mixed]
  | succ r ih =>
    rw [Mixed,pow_succ,mul_assoc]
    intro i j _ _ _
    apply ih
    intro σ
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (h _) (h _))

noncomputable def loss (p : Polynomial ℕ) : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 1
  | r+1, l => p * (loss p r (l+2) * (1+1)) + p^l

theorem mixed_bound (p : Polynomial ℕ) (k : ℕ) (hp : p.eval k = n)
    (r : ℕ) (u : List (Fin n)) (F : G → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : Mixed r u F b) (σ : G) :
    |F σ| ≤ ↑((loss p r u.length).eval k) * (b + massAbs F) := by
  have hm (f : G → ℝ) : 0 ≤ massAbs f :=
    Finset.expect_nonneg (fun _ _ ↦ abs_nonneg _)
  induction r generalizing u F σ with
  | zero =>
    rw [loss,Polynomial.eval_one,Nat.cast_one,one_mul]
    exact (h σ).trans (le_add_of_nonneg_right (hm F))
  | succ r ih =>
    rw [loss,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,hp,
      Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      add_mul,mul_assoc]
    have hf := hm F
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) (pow_nonneg (Nat.cast_nonneg n) _)))
    apply outside _ u _ (by positivity)
    intro i j hi hj hij τ
    have a := ih _ _ (h i j hi hj hij) τ
    simp only [List.length_cons] at a
    refine a.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [hb,mass_delta F i j]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
