import FormalProof4FHE.LWE.GSWOneCircularHintFeaturesSecurity

/-! # A uniform bound on vertex shifts from a hidden random flip -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section
variable {n : ℕ}
local notation "Key" => Bits n
local notation "I" => Fin n

def flip (i : I) (x : Key) : Key := fun j ↦ if j = i then !(x j) else x j

theorem twice (i : I) (x : Key) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem commute (i j : I) (x : Key) : flip i (flip j x) = flip j (flip i x) := by
  funext a
  unfold flip
  split_ifs <;> simp

variable (f : Bits n → ℝ)

noncomputable def step (x : Key) := 𝔼 i, f (flip i x)

theorem slope {δ : ℝ} (h : ∀ x, |f x - step f x| ≤ δ)
    (i : I) (u : Key) : f u - f (flip i u) ≤ n * δ := by
  let g := fun x ↦ f x - f (flip i x)
  obtain ⟨x,_,hm⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  refine (hm u (Finset.mem_univ u)).trans ?_
  have hn : 0 < n := i.pos
  have he : (n:ℝ) * (step f x - step f (flip i x)) = ∑ j, g (flip j x) := by
    unfold step
    rw [← Finset.expect_sub_distrib,Fintype.expect_eq_sum_div_card,Fintype.card_fin,
      mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [commute j i]
  have hu : ∑ j, g (flip j x) ≤ ((n:ℝ)-1) * g x - g x := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_eq_add_neg]
    refine add_le_add ?_ (le_of_eq ?_)
    · refine (Finset.sum_le_sum fun j _ ↦ hm (flip j x) (Finset.mem_univ _)).trans_eq ?_
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ,Fintype.card_fin,Nat.cast_sub hn,Nat.cast_one]
    simp only [g,twice,neg_sub]
  have hx := mul_le_mul_of_nonneg_left (abs_le.mp (h x)).2 (Nat.cast_nonneg (α := ℝ) n)
  have hy := mul_le_mul_of_nonneg_left (abs_le.mp (h (flip i x))).1 (Nat.cast_nonneg (α := ℝ) n)
  dsimp only [g] at he hu ⊢
  linarith

theorem distance {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ x, |f x - step f x| ≤ δ)
    (A : Finset I) (u v : Key) (ha : ∀ j ∉ A, u j = v j) :
    f u - f v ≤ (A.card:ℝ) * (n * δ) := by
  induction A using Finset.induction_on generalizing u with
  | empty =>
    have he : u = v := funext fun j ↦ ha j (Finset.notMem_empty j)
    simp [he]
  | @insert i A hi ih =>
    let z : Key := Function.update u i (v i)
    have hz : f u - f z ≤ n * δ := by
      by_cases ht : u i = v i
      · have hu : z = u := by simp [z,← ht]
        rw [hu,sub_self]
        positivity
      have hh : z = flip i u := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [z,flip]
          cases h₁ : u i <;> cases h₂ : v i <;> simp_all
        simp [z,flip,hj]
      rw [hh]
      exact slope f h i u
    have hr := ih z (by
      intro j hj
      by_cases he : j = i
      · simp [z,he]
      simpa only [z,Function.update_of_ne he] using ha j (by simp [he,hj]))
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith

theorem compare {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ x, |f x - step f x| ≤ δ) (u : Key) :
    |f u - 𝔼 x, f x| ≤ (n:ℝ)^2 * δ := by
  have hr (x y : Key) : f x - f y ≤ (n:ℝ)^2 * δ := by
    simpa only [Finset.card_univ,Fintype.card_fin,sq,mul_assoc] using
      distance f hd h Finset.univ x y (by simp)
  rw [← Finset.expect_const (ι := Key) Finset.univ_nonempty (f u),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  exact abs_le.mpr ⟨by linarith [hr v u],hr u v⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexHint
