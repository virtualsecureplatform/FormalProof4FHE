import FormalProof4FHE.LWE.GSWOneCircularRowAveragesEnergy
import FormalProof4FHE.LWE.GSWOneCircularResponseRankTranslate

/-! # Bounding shifted conditional profiles by mean real rank -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowShiftRank
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open RowAverages (profile deviation part)
open ResponseRank (translates)
open Extrapolate (score)

/-! ## A bound at secret-dependent points by average translation rank -/

section

variable {J G : Type} [Fintype J] [Fintype G] [AddCommGroup G]

theorem point (f : G → ℝ) (a : G) :
    (f a)^2 ≤ ((translates f).rank:ℝ) * 𝔼 y, (f y)^2 := by
  let H := fun y ↦ f (y+a)
  have hx : (translates H).rank ≤ (translates f).rank := by
    have he : translates H = Matrix.of (fun x y ↦ translates f x (y+a)) := by
      ext x y
      simp only [H,translates,Matrix.of_apply]
      rw [sub_add_eq_add_sub]
    rw [he]
    exact NativeProtocol.pull_rank (translates f) id (fun y ↦ y+a)
  have ht : (𝔼 y, (H y)^2) = 𝔼 y, (f y)^2 :=
    Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ ↦ rfl)
  have hp := ResponseRank.value H
  rw [ht,show H 0 = f a by simp [H]] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx)
    (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _))

noncomputable def meanRank (F : J → G → ℝ) := 𝔼 j, ((translates (F j)).rank:ℝ)

theorem absolute (F : J → G → ℝ) (a : J → G) :
    (𝔼 j, |F j (a j)|)^2 ≤ meanRank F * 𝔼 j, 𝔼 y, (F j y)^2 := by
  let r (j : J) : ℝ := (translates (F j)).rank
  let e (j : J) := 𝔼 y, (F j y)^2
  have hr (j : J) : 0 ≤ r j := Nat.cast_nonneg _
  have he (j : J) : 0 ≤ e j := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hp (j : J) : |F j (a j)| ≤ Real.sqrt (r j) * Real.sqrt (e j) := by
    rw [← Real.sqrt_mul (hr j),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (point _ _)
  refine (pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.expect_le_expect fun j _ ↦ hp j) 2).trans
    ((Finset.expect_mul_sq_le_sq_mul_sq _ (fun j ↦ Real.sqrt (r j))
      (fun j ↦ Real.sqrt (e j))).trans ?_)
  simp only [Real.sq_sqrt (hr _),Real.sq_sqrt (he _)]
  exact le_rfl

end

/-! ## Two arbitrary sets of target phases -/

section

variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
local notation "Key" => I → Bool
local notation "Test" => (I → G) → G → ℝ

noncomputable def response (D : Test) (P : (Key) → ProbComp G) (s : Key) :=
  deviation D s (P s)

noncomputable def price (D : Test) (P : (Key) → ProbComp G) := meanRank (response D P)

theorem target (D : Test) (P : (Key) → ProbComp G) (a : (Key) → G)
    (h : ∀ A b, D A b ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 s, |response D P s (a s)|)^2 ≤ price D P * ((1/4:ℝ) / 2^Fintype.card I) :=
  (absolute _ _).trans (mul_le_mul_of_nonneg_left (RowAverages.square_mean D P h)
    (Finset.expect_nonneg fun _ _ ↦ Nat.cast_nonneg _))

theorem two (D : Test) (P : (Key) → ProbComp G) (a b : (Key) → G)
    (h : ∀ A y, D A y ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 s, |response D P s (a s) - response D P s (b s)|)^2 ≤
      price D P / 2^Fintype.card I := by
  let X := 𝔼 s, |response D P s (a s)|
  let Y := 𝔼 s, |response D P s (b s)|
  have hu : (𝔼 s, |response D P s (a s) - response D P s (b s)|) ≤ X+Y := by
    unfold X Y
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun s _ ↦ abs_sub _ _
  refine (pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) hu 2).trans ?_
  have ha : X^2 ≤ price D P * ((1/4:ℝ) / 2^Fintype.card I) := target D P a h
  have hb : Y^2 ≤ price D P * ((1/4:ℝ) / 2^Fintype.card I) := target D P b h
  rw [show price D P / 2^Fintype.card I =
    4 * (price D P * ((1/4:ℝ) / 2^Fintype.card I)) by ring]
  linarith [sq_nonneg (X-Y)]

end

end FormalProof4FHE.LWE.GSWOneCircular.RowShiftRank
