import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksTwoRows

/-! # Orthogonal collision indicators for one block -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy

section

open LeftoverHash (binarySubsetSum tableEquivAt binaryCollisionCoordinate
  binarySubsetSum_collision_iff binarySubsetSum_eq_head_add)

variable {I G : Type} [Fintype I] [LinearOrder I] [AddCommGroup G] [Fintype G]
local notation "B" => I → Bool
local notation "A" => I → G
local notation "K" => (Fintype.card G:ℝ)
noncomputable def pulse (x y : B) (C : A) : ℝ :=
  if x = y then 0 else K * flag (binarySubsetSum C y = binarySubsetSum C x) - 1

noncomputable def delta (x y : B) (J : (A) → ℝ) :=
  (𝔼 C, J (force C x y)) - 𝔼 C, J C

theorem pulse_mean (x y : B) (J : (A) → ℝ) :
    (𝔼 C, pulse x y C * J C) = delta x y J := by
  by_cases h : x = y
  · subst y
    simp [pulse,delta,force]
  simp only [pulse,ite_eq_right h,sub_mul,one_mul,mul_assoc,Finset.expect_sub_distrib,
    ← Finset.mul_expect,force_mean x y h,delta]

theorem pulse_zero (x y : B) : (𝔼 C : I → G, pulse x y C) = 0 := by
  simpa only [mul_one,delta,Finset.expect_const Finset.univ_nonempty,sub_self]
    using pulse_mean x y (fun _ : I → G ↦ 1)

theorem pulse_norm (x y : B) :
    (𝔼 C : I → G, pulse x y C * pulse x y C) ≤ K := by
  rw [pulse_mean,delta,pulse_zero,sub_zero]
  apply Finset.expect_le Finset.univ_nonempty
  intro C _
  unfold pulse flag
  split_ifs <;> simp
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card G)]

theorem keep (i : I) (x z : B) (hz : x i = z i)
    (T : {j : I // j ≠ i} → G) (w : G) :
    pulse x z ((tableEquivAt i).symm (w,T)) =
      pulse x z ((tableEquivAt i).symm (0,T)) := by
  have he (v : G) (b : B) :
      binarySubsetSum ((tableEquivAt i).symm (v,T)) b =
        (if b i then v else 0) +
        ∑ j ∈ Finset.univ.erase i, if b j then (tableEquivAt i).symm (0,T) j else 0 := by
    rw [binarySubsetSum_eq_head_add _ b i]
    congr 1
    · simp [tableEquivAt]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [tableEquivAt,(Finset.mem_erase.mp hj).1]
  simp only [pulse,he,hz,add_right_inj]

theorem vanish (i : I) (x y z : B) (hy : x i ≠ y i) (hz : x i = z i) :
    (𝔼 C : I → G, pulse x y C * pulse x z C) = 0 := by
  have hn : x ≠ y := fun e ↦ hy (congrFun e i)
  let e := tableEquivAt (G := G) i
  have hh := Fintype.expect_equiv e.symm
    (fun t ↦ pulse x y (e.symm t) * pulse x z (e.symm t))
    (fun C ↦ pulse x y C * pulse x z C) (fun _ ↦ rfl)
  rw [← hh,← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  suffices hs : ∀ T, (𝔼 w, pulse x y (e.symm (w,T)) * pulse x z (e.symm (w,T))) = 0 by
    simp only [hs,Finset.expect_const Finset.univ_nonempty]
  intro T
  have ha (w : G) : pulse x y (e.symm (w,T)) =
      (if w = binaryCollisionCoordinate i T x y then K else 0) - 1 := by
    rw [pulse,ite_eq_right hn,flag,eq_comm (a := binarySubsetSum _ y)]
    simp only [e,binarySubsetSum_collision_iff i x y hy,mul_ite,mul_zero,mul_one]
  simp only [ha,show ∀ w : G, pulse x z (e.symm (w,T)) = pulse x z (e.symm (0,T)) from
    keep i x z hz T,← Finset.expect_mul,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]
  rw [Fintype.expect_eq_sum_div_card]
  simp

theorem orthogonal (x : B) {y z : B} (hne : y ≠ z) :
    (𝔼 C : I → G, pulse x y C * pulse x z C) = 0 := by
  let i := (differing hne).val
  have hi : y i ≠ z i := (differing hne).property
  by_cases hy : x i = y i
  · simp_rw [mul_comm (pulse x y _)]
    exact vanish i x z y (hy ▸ hi) hy
  have hz : x i = z i := by
    cases h : x i <;> cases a : y i <;> cases b : z i <;> simp_all
  exact vanish i x y z hy hz

end

/-! ## Change of acceptance for a family of tests selected by the second opening -/

section

open LeftoverHash (binarySubsetSum tableEquivAt binaryCollisionCoordinate
  binarySubsetSum_collision_iff binarySubsetSum_eq_head_add)

variable {I G : Type} [Fintype I] [LinearOrder I] [AddCommGroup G] [Fintype G]
local notation "B" => I → Bool
local notation "A" => I → G
local notation "K" => (Fintype.card G:ℝ)
noncomputable def blend (x : B) (a : (B) → ℝ) (C : A) :=
  ∑ y, a y * pulse x y C

theorem pair_mean (x : B) (a : (B) → ℝ) (J : (A) → ℝ) :
    (𝔼 C, blend x a C * J C) = ∑ t, a t * delta x t J := by
  simp only [blend,Finset.sum_mul,mul_assoc,Finset.expect_sum_comm,← Finset.mul_expect,pulse_mean]

theorem blend_energy (x : B) (a : (B) → ℝ) :
    (𝔼 C : I → G, (blend x a C)^2) ≤ K * ∑ y, (a y)^2 := by
  simp only [sq,pair_mean,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← pulse_mean]
  simp_rw [mul_comm (pulse x y _)]
  rw [pair_mean,Finset.sum_eq_single y]
  · rw [← pulse_mean]
    have h := mul_le_mul_of_nonneg_left (pulse_norm (G := G) x y) (sq_nonneg (a y))
    nlinarith only [h]
  · intro z _ hn
    rw [← pulse_mean,orthogonal x hn,mul_zero]
  simp

theorem total_energy (x : B) (J : (A) → ℝ) (hj : ∀ C, |J C| ≤ 1) :
    ∑ y, (delta x y J)^2 ≤ K := by
  let a := fun y ↦ delta x y J
  have ht : (𝔼 C, 2 * K * (blend x a C * J C)) ≤
      𝔼 C : I → G, ((blend x a C)^2 + K^2) := by
    apply Finset.expect_le_expect
    intro C _
    have hh : (J C)^2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith only [hj C,abs_nonneg (J C)]
    nlinarith only [sq_nonneg (blend x a C - K * J C),mul_le_mul_of_nonneg_left hh (sq_nonneg K)]
  rw [← Finset.mul_expect,pair_mean,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty] at ht
  have he := blend_energy (G := G) x a
  change (∑ y, (a y)^2) ≤ K
  apply le_of_mul_le_mul_left _ (by positivity : 0 < K)
  rw [show (∑ t, a t * delta x t J) = ∑ t, (a t)^2 by simp only [a,sq]] at ht
  linarith only [he,ht]

theorem menu_energy {L : Type} [Fintype L] (x : B) (tag : (B) → L) (J : L → (A) → ℝ)
    (hj : ∀ z C, |J z C| ≤ 1) :
    (𝔼 y, (delta x y (J (tag y)))^2) ≤ Fintype.card L * K / Fintype.card (I → Bool) := by
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (b := ∑ y, ∑ z, (delta x y (J z))^2)
    (Finset.sum_le_sum fun y _ ↦ Finset.single_le_sum
      (f := fun z ↦ (delta x y (J z))^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (tag y))) ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun z _ ↦ total_energy x (J z) (hj z))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end

/-! ## One row with a bounded number of tests -/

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

noncomputable def tolerance (j : ℕ) := Real.sqrt (repeatLoss j)

theorem tolerance_small : negligible (fun j ↦ ENNReal.ofReal (tolerance j)) := by
  have hn (j : ℕ) : 0 ≤ repeatLoss j := by unfold repeatLoss; positivity
  apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
  simpa only [tolerance,Real.sq_sqrt (hn _)] using repeat_small

def Menu {α : Type} (j : ℕ) (f : Half j → α) :=
  (Finset.univ.image f).card ≤ HelperEntropy.allowance j

theorem one_row {α : Type} (x : Half k) (f : Half k → α) (hf : Menu k f)
    (J : α → RowsHalf k → ℝ) (hj : ∀ a C, |J a C| ≤ 1) :
    |(𝔼 y, 𝔼 C, J (f y) (force C x y)) - 𝔼 y, 𝔼 C, J (f y) C| ≤ tolerance k := by
  let S := Finset.univ.image f
  let t : Half k → S := fun y ↦ ⟨f y,Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩
  have hm := menu_energy x t (fun i ↦ J i.val) (fun _ ↦ hj _)
  rw [tolerance,Real.le_sqrt (abs_nonneg _) (by unfold repeatLoss; positivity),
    sq_abs,← Finset.expect_sub_distrib]
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans (hm.trans ?_)
  rw [repeatLoss,Fintype.card_coe,mul_comm (Fintype.card (Image k):ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hf) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem common_menu {α L : Type} [Fintype L] (e : Half k → L) (g : L → α)
    (h : Fintype.card L ≤ HelperEntropy.allowance k) : Menu k (fun y ↦ g (e y)) := by
  unfold Menu
  refine le_trans ?_ ((Finset.card_image_le (s := Finset.univ)
    (f := g)).trans (Finset.card_univ.le.trans h))
  apply Finset.card_le_card
  intro a ha
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨e y,Finset.mem_univ _,rfl⟩

end

/-! ## Hiding both prescribed relations from tests selected by hints -/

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

variable {α : Type}
def Limited (j : ℕ) (f : PairHalf j → α) :=
  (∀ b, Menu j (fun a ↦ f (a,b))) ∧ (∀ a, Menu j (fun b ↦ f (a,b)))

theorem as_pair {X Y : Type} [Fintype X] [Fintype Y] (F : X × Y → ℝ) :
    (𝔼 u, F u) = 𝔼 a, 𝔼 b, F (a,b) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]

theorem split_mean (F : Projection k → ℝ) :
    (𝔼 C, F C) = 𝔼 A, 𝔼 B, F ((splitRows k π).symm (A,B)) := by
  rw [← as_pair (fun t ↦ F ((splitRows k π).symm t))]
  exact (Fintype.expect_equiv (splitRows k π).symm _ _ (fun _ ↦ rfl)).symm

theorem two_menus (x : PairHalf k) (f : PairHalf k → α) (hf : Limited k f)
    (J : α → Projection k → ℝ) (hj : ∀ a C, |J a C| ≤ 1) :
    |(𝔼 y, 𝔼 C, J (f y) (plantedRows k π C x y)) - 𝔼 y, 𝔼 C, J (f y) C| ≤
      tolerance k + tolerance k := by
  let e := splitRows k π
  let K := fun z (A B : RowsHalf k) ↦ J z (e.symm (A,B))
  let c := fun a (A : RowsHalf k) ↦ force A x.1 a
  let d := fun b (B : RowsHalf k) ↦ force B x.2 b
  rw [as_pair,as_pair (fun y ↦ 𝔼 C, J (f y) C)]
  simp only [split_mean k π,plantedRows,Equiv.apply_symm_apply]
  refine (abs_sub_le _ (𝔼 a, 𝔼 b, 𝔼 A, 𝔼 B, K (f (a,b)) (c a A) B) _).trans
    (add_le_add ?_ ?_)
  · apply uniform_bound
    intro a
    rw [Finset.expect_comm,Finset.expect_comm (f := fun b A ↦ 𝔼 B, K (f (a,b)) (c a A) B)]
    apply uniform_bound
    intro A
    exact one_row k x.2 _ (hf.2 a) (fun z B ↦ K z (c a A) B) (fun _ _ ↦ hj _ _)
  rw [Finset.expect_comm,Finset.expect_comm (f := fun a b ↦ 𝔼 A, 𝔼 B, K (f (a,b)) A B)]
  apply uniform_bound
  intro b
  exact one_row k x.1 _ (hf.1 b) (fun z A ↦ 𝔼 B, K z A B) (fun z A ↦ by
    rw [abs_le]
    exact ⟨Finset.le_expect Finset.univ_nonempty fun _ _ ↦ (abs_le.mp (hj z _)).1,
      Finset.expect_le Finset.univ_nonempty fun _ _ ↦ (abs_le.mp (hj z _)).2⟩)

end

end FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
