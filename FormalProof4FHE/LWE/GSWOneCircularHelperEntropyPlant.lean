import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyEnvironment

/-! # Choosing one marked row after sampling the two block values -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section

open LeftoverHash (binarySubsetSum tableEquivAt binaryCollisionCoordinate binarySubsetSum_collision_iff)
variable {D G : Type} [Fintype D] [LinearOrder D] [AddCommGroup G]
/-- Fill one distinguished entry from the other entries. -/
def forceAt (j : D) (A : D → G) (x y : D → Bool) :=
  let T := tableEquivAt (G := G) j
  T.symm (binaryCollisionCoordinate j (T A).2 x y,(T A).2)

theorem force_image (j : D) (A : D → G) {x y : D → Bool} (h : x j ≠ y j) :
    binarySubsetSum (forceAt j A x y) x = binarySubsetSum (forceAt j A x y) y :=
  (binarySubsetSum_collision_iff j x y h _ _).mpr rfl

def differing {x y : D → Bool} (hne : x ≠ y) : {j : D // x j ≠ y j} :=
  let T := Finset.univ.filter fun j ↦ x j ≠ y j
  have ht : T.Nonempty := by
    by_contra h
    apply hne
    funext j
    by_contra hj
    exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  ⟨T.min' ht,(Finset.mem_filter.mp (T.min'_mem ht)).2⟩

def force (A : D → G) (x y : D → Bool) :=
  if h : x ≠ y then forceAt (differing h).val A x y else A

theorem force_equal (A : D → G) (x y : D → Bool) :
    binarySubsetSum (force A x y) x = binarySubsetSum (force A x y) y := by
  by_cases h : x ≠ y
  · rw [force,dite_eq_left h]
    exact force_image _ _ (differing h).property
  rw [not_ne_iff.mp h]

theorem force_away (j i : D) (hi : i ≠ j) (A : D → G) (x y : D → Bool) :
    forceAt j A x y i = A i := by
  simp [forceAt,tableEquivAt,hi]

variable [Fintype G]

theorem force_mean (x y : D → Bool) (hne : x ≠ y) (F : (D → G) → ℝ) :
    (Fintype.card G : ℝ) *
        (𝔼 A, flag (binarySubsetSum A y = binarySubsetSum A x) * F A) =
      𝔼 A, F (force A x y) := by
  let j := (differing hne).val
  have hj : x j ≠ y j := (differing hne).property
  let T := tableEquivAt (G := G) j
  have he (f : (D → G) → ℝ) :
      (𝔼 A, f A) = 𝔼 B, 𝔼 u, f (T.symm (u,B)) := by
    have h := Fintype.expect_equiv T.symm (fun t ↦ f (T.symm t)) f (fun _ ↦ rfl)
    rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm] at h
    exact h.symm
  rw [he,he (fun A ↦ F (force A x y)),Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro B _
  let z := binaryCollisionCoordinate j B x y
  have hF (u : G) : force (T.symm (u,B)) x y = T.symm (z,B) := by
    rw [force,dite_eq_left hne]
    change T.symm (binaryCollisionCoordinate j (T (T.symm (u,B))).2 x y,
      (T (T.symm (u,B))).2) = _
    rw [Equiv.apply_symm_apply]
  have hz (u : G) : flag (binarySubsetSum (T.symm (u,B)) y = binarySubsetSum (T.symm (u,B)) x) =
      if u = z then (1:ℝ) else 0 := by
    rw [flag,eq_comm (a := binarySubsetSum _ y),binarySubsetSum_collision_iff j x y hj]
  simp only [hF,hz,Finset.expect_const Finset.univ_nonempty]
  rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  simp

end

/-! ## Changing one row in each half of the projection -/

section
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)

open LeftoverHash (binarySubsetSum)
variable (π : Split k)
abbrev RowsHalf (j : ℕ) := Fin (blockDim j) → Image j
abbrev PairHalf (j : ℕ) := Half j × Half j

def splitRows : Projection k ≃ (RowsHalf k × RowsHalf k) where
  toFun C := (fun i ↦ C (π (.inl i)),fun i ↦ C (π (.inr i)))
  invFun A := Matrix.of (fun i ↦ Sum.elim A.1 A.2 (π.symm i))
  left_inv C := by
    ext i j
    obtain ⟨i,rfl⟩ := π.surjective i
    cases i <;> simp
  right_inv A := by ext i j <;> simp

def plantedRows (C : Projection k) (x y : PairHalf k) : Projection k :=
  let e := splitRows k π
  e.symm (force (e C).1 x.1 y.1,force (e C).2 x.2 y.2)

def labels (C : Projection k) :=
  Prod.map (firstImage k π C) (secondImage k π C)

theorem label_split (C : Projection k) (x : PairHalf k) : labels k π C x =
    (binarySubsetSum (splitRows k π C).1 x.1,binarySubsetSum (splitRows k π C).2 x.2) := rfl

theorem planted_labels (C : Projection k) (x y : PairHalf k) :
    labels k π (plantedRows k π C x y) x = labels k π (plantedRows k π C x y) y := by
  have he (A : RowsHalf k × RowsHalf k) (t : PairHalf k) :
      labels k π ((splitRows k π).symm A) t =
        (binarySubsetSum A.1 t.1,binarySubsetSum A.2 t.2) := by
    rw [label_split,Equiv.apply_symm_apply]
  simp only [plantedRows,he]
  rw [force_equal _ x.1 y.1,force_equal _ x.2 y.2]

def different (x y : PairHalf k) := x.1 ≠ y.1 ∧ x.2 ≠ y.2

theorem planted_mean (x y : PairHalf k) (hd : different k x y) (F : Projection k → ℝ) :
    (Fintype.card (Image k × Image k) : ℝ) *
        (𝔼 C, flag (labels k π C y = labels k π C x) * F C) =
      𝔼 C, F (plantedRows k π C x y) := by
  let e := splitRows k π
  have hm (f : Projection k → ℝ) :
      (𝔼 C, f C) = 𝔼 A, 𝔼 B, f (e.symm (A,B)) := by
    have h := Fintype.expect_equiv e.symm (fun t ↦ f (e.symm t)) f (fun _ ↦ rfl)
    rw [← Finset.univ_product_univ,Finset.expect_product] at h
    exact h.symm
  have he (A B : RowsHalf k) (t : PairHalf k) :
      labels k π (e.symm (A,B)) t =
        (binarySubsetSum A t.1,binarySubsetSum B t.2) := by
    rw [label_split,show splitRows k π = e from rfl,Equiv.apply_symm_apply]
  have hf (A B : RowsHalf k) :
      plantedRows k π (e.symm (A,B)) x y =
      e.symm (force A x.1 y.1,force B x.2 y.2) := by
    simp only [plantedRows,e,Equiv.apply_symm_apply]
  have ha (X Y : Prop) : flag (X ∧ Y) = flag X * flag Y := by
    by_cases hX : X <;> by_cases hY : Y <;> simp [flag,hX,hY]
  rw [hm,hm (fun C ↦ F (plantedRows k π C x y))]
  simp only [he,Prod.mk.injEq,hf,ha,mul_assoc,← Finset.mul_expect,
    Fintype.card_prod,Nat.cast_mul]
  rw [Finset.mul_expect]
  conv_lhs =>
    rhs
    arg 2
    ext A
    rw [mul_left_comm,force_mean _ _ hd.2]
  rw [force_mean _ _ hd.1]

end

/-! ## Conditioning the two blocks as a single pair -/

section
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)

open LeftoverHash (binarySubsetSum)
variable (π : Split k)
theorem product_fiber (C : Projection k) (x y : Half k) :
    fiber (labels k π C) (labels k π C (x,y)) =
      fiber (firstImage k π C) (firstImage k π C x) ×ˢ
      fiber (secondImage k π C) (secondImage k π C y) := by
  ext ⟨a,b⟩
  simp only [fiber,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and]
  simp [labels]

theorem product_grid (C : Projection k) (F : PairHalf k → PairHalf k → ℝ) :
    resample (labels k π C) F = grid (firstImage k π C) (secondImage k π C)
      (fun x x' y y' ↦ F (x,y) (x',y')) := by
  unfold grid resample
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro x _
  simp only [product_fiber,Finset.expect_product]
  rw [Finset.expect_comm]

noncomputable def repeated (x y : PairHalf k) := flag (¬different k x y)

theorem repetition (C : Projection k) :
    resample (labels k π C) (repeated k) ≤ repeatLoss k + repeatLoss k := by
  have he (g : Half k → Image k) :
      resample g (fun x y ↦ flag (x=y)) ≤ repeatLoss k :=
    resample_few g Eq (allowance k) (equality_small k)
  let A := fun (x x' _ _ : Half k) ↦ flag (x = x')
  let B := fun (_ _ y y' : Half k) ↦ flag (y = y')
  have hA : grid (firstImage k π C) (secondImage k π C) A ≤ repeatLoss k := by
    simpa only [grid,A,resample_const] using he (firstImage k π C)
  have hB : grid (firstImage k π C) (secondImage k π C) B ≤ repeatLoss k := by
    unfold grid B
    rw [resample_const]
    exact he _
  rw [product_grid]
  refine le_trans ?_ (add_le_add hA hB)
  rw [← grid_add]
  apply grid_mono
  intro x x' y y' _ _
  by_cases h : x = x' <;> by_cases h' : y = y' <;>
    simp [repeated,different,A,B,flag,h,h']

end

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
