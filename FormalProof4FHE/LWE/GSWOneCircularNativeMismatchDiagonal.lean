import FormalProof4FHE.LWE.GSWOneCircularNativeMismatchUniform

/-! # Exactly accounting for key collisions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMismatch
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeExtend (medium)
open NativeCoupled (unwrap mirror response form)
open Sketch (accept)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
open NativeProjection (E H test)
open NativeCoupled (common independent)
noncomputable def value (D : offer) (s t : Ks) :=
  NativeCoupled.sample (medium k) (E k) (test k D) s t

theorem off (D : offer) (s t : Ks) (h : s ≠ t) :
    value k D s t = score idealView D := by
  rw [value,test,uniform _ _ _ _ _ _ h,NativePublic.ideal_eq]

theorem diagonal (D : offer) (t : Ks) :
    (𝔼 s, value k D s t) - score idealView D =
      (value k D t t - score idealView D) / (2:ℝ)^N := by
  have he (s : Ks) : value k D s t - score idealView D =
      if s = t then value k D t t - score idealView D else 0 := by
    by_cases h : s = t
    · simp [h]
    simp [h,off k D s t h]
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score idealView D),
    ← Finset.expect_sub_distrib]
  rw [Finset.expect_const Finset.univ_nonempty]
  conv_lhs => arg 2; ext s; rw [he s]
  rw [Fintype.expect_eq_sum_div_card]
  simp [Bits]

theorem collision (D : offer) :
    independent k (E k) (test k D) - score idealView D =
      (common k (E k) (test k D) - score idealView D) / (2:ℝ)^N := by
  let a := score idealView D
  change (𝔼 t, 𝔼 s, value k D s t) - a = ((𝔼 t, value k D t t) - a) / _
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty a,
    ← Finset.expect_sub_distrib,← Finset.expect_sub_distrib]
  simp only [a,diagonal]
  simp only [Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  ring

private theorem scale_gap (x y z c : ℝ) (h : y - z = (x - z) / c) (hp : 1 ≤ c) :
    |x - y| = (1 - 1 / c) * |x - z| := by
  have hn : 0 ≤ 1 - 1 / c := sub_nonneg.mpr (div_le_self (by norm_num) hp)
  have he : x - y = (1 - 1/c) * (x-z) := by
    rw [← sub_add_cancel y z,h]
    ring
  rw [he,abs_mul,abs_of_nonneg hn]

theorem factor (D : offer) :
    NativeProjection.difference k D =
      (1 - 1 / (2:ℝ)^N) * NativeProjection.gap k D := by
  rw [NativeProjection.difference,NativeProjection.gap,NativeProjection.uniform_eq]
  exact scale_gap _ _ _ _ (collision k D) (one_le_pow₀ (by norm_num))

/-- Only the second key changes, at a single designated coordinate. -/
noncomputable def changed (i : Fin N) (D : offer) :=
  𝔼 s : Ks, value k D s (Function.update s i (!(s i)))

theorem changed_eq (i : Fin N) (D : offer) : changed k i D = score idealView D := by
  unfold changed
  refine Eq.trans ?_ (Finset.expect_const (ι := Ks) Finset.univ_nonempty _)
  refine Finset.expect_congr rfl fun s _ ↦ off k D s _ ?_
  intro h
  have he := congrFun h i
  simp at he

noncomputable def distance (i : Fin N) (D : offer) :=
  |common k (E k) (test k D) - changed k i D|

theorem distance_eq (i : Fin N) (D : offer) :
    distance k i D = NativeProjection.gap k D := by
  rw [distance,changed_eq,NativeProjection.gap,NativeProjection.uniform_eq]

theorem finite (hk : 2 ≤ k) (i : Fin N) (D : offer) :
    |advantage g N pub (fresh k) D - distance k i D| ≤
      NativeProjection.loss k + |score zeroView D - score idealView D| := by
  rw [distance,changed_eq]
  change |(|score realView D - score zeroView D|) - _| ≤ _
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans
    (add_le_add ((abs_sub_comm _ _).le.trans (NativeProjection.close k hk D)) le_rfl)

def Secure (a : ∀ j, Fin (dimension j)) := ∀ (P : Polynomial ℕ) (D : ∀ j, ViewObserver j),
  Small D P → negligible (fun j ↦ ENNReal.ofReal (distance j (a j) (D j)))

theorem agrees (hl : Hard dimension) (a : ∀ j, Fin (dimension j))
    (P : Polynomial ℕ) (D : ∀ j, ViewObserver j) (hd : Small D P) :
    negligible (fun j ↦ ENNReal.ofReal |advantage (native j) (dimension j) (publicSamples j)
      (fresh j) (D j) - distance j (a j) (D j)|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativeProjection.loss_small
    (NativeFlip.zero_to_ideal hl P D hd))
  filter_upwards [eventually_ge_atTop 2] with j hj
  exact ENNReal.ofReal_le_ofReal (finite j hj (a j) (D j))

theorem circular_iff (hl : Hard dimension) (a : ∀ j, Fin (dimension j)) :
    Circular ↔ Secure a := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (agrees hl a P D hd))
    intro j
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [← neg_sub]
    exact neg_le_abs _
  intro hs P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hs P D hd) (agrees hl a P D hd))
  intro j
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.NativeMismatch
