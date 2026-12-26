import FormalProof4FHE.LWE.GSWOneCircularNativeOrbitFamily

/-! # Mean absolute discrepancy before averaging the secret -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeConditional

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit (Circular)
open NativeMeasure (Marks Hides self law Budget measure parity low)
open NativeOrbit (actual Hidden law_eq as_expectation mean_square)
open NativeShift (shifted shifted_gates)
open NativeDiagonal (probe)
open Extrapolate (score)
open BoundedMoment

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Rate" => Bits (dimension k) → ViewObserver k
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N (publicSamples k)
local notation "R" => wideRadius k
local notation "t" => retries k
local notation "δ" => Reduction.loss (count k) (wideRadius k) (retries k) (dimension k)
local notation "Rows" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Weight" => Fin (dimension k + 1)

/-! ## Mean absolute Walsh coefficients for each secret -/

noncomputable def moment (Z : Label) (d : Rate) :=
  𝔼 s, |probe s fun x ↦ law k Z s (d x)|

theorem moment_nonneg (Z : Label) (d : Rate) : 0 ≤ moment k Z d :=
  Finset.expect_nonneg fun _ _ ↦ abs_nonneg _

theorem moment_sq (Z : Label) (d : Rate) :
    (moment k Z d)^2 ≤ NativeOrbit.second k (actual k Z) d := by
  have he (s : Ks) : probe s (fun x ↦ law k Z s (d x)) =
      expectation (actual k Z s) (fun y ↦ NativeOrbit.point k d s y) := by
    simp only [NativeOrbit.point,probe,HelperEntropy.exchange,expectation_const_mul,← as_expectation,law_eq]
  unfold moment NativeOrbit.second
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [sq_abs,he]
  exact mean_square _ _

def translated (D : offer) (X : Rows) : Rate := fun x ↦ shifted k D (X x)

theorem maximize (Z : Label) (D : offer) :
    ∃ X : Rows, ∀ Y, moment k Z (translated k D Y) ≤ moment k Z (translated k D X) := by
  obtain ⟨X,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun X ↦ moment k Z (translated k D X)) Finset.univ_nonempty
  exact ⟨X,fun Y ↦ hx Y (Finset.mem_univ _)⟩

theorem ideal_mean (Z : Label) (s : Ks) (D : offer) :
    (𝔼 v : Body, law k Z s (shifted k D (0,v))) = score uniformView D := by
  simp only [NativeMeasure.shifted_law,NativePublic.ideal_eq]
  exact NativePublic.all_random (fresh k) s (Z s) _

theorem probe_avg {A : Type} [Fintype A] (s : Ks) (f : A → Ks → ℝ) :
    probe s (fun x ↦ 𝔼 a, f a x) = 𝔼 a, probe s (f a) := by
  simp only [probe,Finset.mul_expect]
  rw [Finset.expect_comm]

theorem averaged (Z : Label) (D : offer) {ε : ℝ}
    (he : ∀ X, moment k Z (translated k D X) ≤ ε) (U : Body → Rows) :
    (𝔼 s, |probe s fun x ↦ 𝔼 v, law k Z s (shifted k D (U v x))|) ≤ ε := by
  refine le_trans ?_ (Finset.expect_le Finset.univ_nonempty (fun v _ ↦ he (U v)))
  unfold moment translated
  rw [Finset.expect_comm (f := fun v s ↦ |probe s fun x ↦ law k Z s (shifted k D (U v x))|)]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [probe_avg k s (fun v x ↦ law k Z s (shifted k D (U v x)))]
  exact Finset.abs_expect_le _ _

noncomputable def difference (Z : Label) (s : Ks) (D : offer) :=
  law k Z s D - score uniformView D

theorem averaged_centered (Z : Label) (D : offer) {ε : ℝ}
    (he : ∀ X, moment k Z (translated k D X) ≤ ε) (U : Body → Rows) :
    (𝔼 s, |probe s fun x ↦ (𝔼 v, law k Z s (shifted k D (U v x))) - score uniformView D|)
      ≤ ε + ε := by
  have ha := averaged k Z D he (fun v _ ↦ (0,v))
  simp only [ideal_mean] at ha
  refine le_trans ?_ (add_le_add (averaged k Z D he U) ha)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [NativeDiagonal.probe_linear]
  exact abs_sub _ _

/-! ## Isolating one possible intersection size -/

open NativeMeasure (check slide shifted_law slide_run residual_eq countAt count_le randomize)
open NativeBias (uniform_average)

def mask (a : Weight) (v : Body) : Rows := fun x ↦ slide (check x a.val) v

noncomputable def part (Z : Label) (D : offer) (a : Weight) (s x : Ks) :=
  if measure x s = a then difference k Z s D else 0

theorem select (Z : Label) (D : offer) (a : Weight) (s x : Ks) :
    |part k Z D a s x -
      ((𝔼 v, law k Z s (shifted k D (mask k a v x))) - score uniformView D)| ≤ δ := by
  have he : measure x s = a ↔ countAt x s = a.val := Fin.ext_iff
  simp only [part,he,difference,mask,shifted_law,slide_run,residual_eq]
  split
  · next ha =>
    simp only [ha,sub_self,Int.cast_zero,zero_smul,
      show ((0,0) : Obs) = 0 from rfl,zero_add,Finset.expect_const Finset.univ_nonempty,
      law,abs_zero]
    unfold Reduction.loss
    positivity
  next ha =>
    rw [zero_sub,abs_neg,NativePublic.ideal_eq]
    have hh := count_le x s
    exact randomize R t N s (Z s) _ ((a.val : ℤ) - countAt x s) (by omega) (by omega)

theorem probe_diff (s : Ks) (f g : Ks → ℝ) {η : ℝ}
    (h : ∀ x, |f x - g x| ≤ η) : |probe s f - probe s g| ≤ η := by
  unfold probe
  refine uniform_average _ _ fun x ↦ ?_
  rw [← mul_sub,abs_mul,NativeDiagonal.signs]
  split <;> simpa using h x

theorem part_le (Z : Label) (D : offer) {ε : ℝ}
    (he : ∀ X, moment k Z (translated k D X) ≤ ε) (a : Weight) :
    (𝔼 s, |probe s (part k Z D a s)|) ≤ δ + (ε + ε) := by
  refine le_trans ?_ (add_le_add le_rfl (averaged_centered k Z D he (mask k a)))
  rw [← Finset.expect_const (s := (Finset.univ : Finset Ks)) Finset.univ_nonempty δ,
    ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ sub_le_iff_le_add.mp
    ((le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans
      (probe_diff k s _ _ (select k Z D a s))))

/-! ## Adding the signed coefficients recovers the conditional gap -/

noncomputable def polarity (a : Weight) : ℝ := if low a.val then -1 else 1

theorem identify (Z : Label) (D : offer) (s : Ks) :
    (∑ a : Weight, polarity k a * probe s (part k Z D a s)) = difference k Z s D := by
  simp only [probe,Finset.mul_expect,← Finset.expect_sum_comm]
  refine (Finset.expect_congr rfl (g := fun _ ↦ difference k Z s D) ?_).trans
    (Finset.expect_const Finset.univ_nonempty _)
  intro x _
  simp only [part,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [polarity,NativeDiagonal.signs,NativeMeasure.measure,parity]
  split <;> ring

theorem pointwise (Z : Label) (D : offer) (s : Ks) :
    |difference k Z s D| ≤ ∑ a : Weight, |probe s (part k Z D a s)| := by
  rw [← identify k Z D s]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul,polarity]
  split <;> simp

/-- Absolute values precede the secret average. -/
noncomputable def gap (Z : Label) (D : offer) :=
  𝔼 s, |difference k Z s D|

theorem finite (Z : Label) (D : offer) {ε : ℝ}
    (he : ∀ X, moment k Z (translated k D X) ≤ ε) :
    gap k Z D ≤ ((N+1:ℕ):ℝ) * (δ + (ε + ε)) := by
  refine (Finset.expect_le_expect fun s _ ↦ pointwise k Z D s).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun a _ ↦ part_le k Z D he a).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.NativeConditional
