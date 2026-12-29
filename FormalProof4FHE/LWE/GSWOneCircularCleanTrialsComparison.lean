import FormalProof4FHE.LWE.GSWOneCircularExposedGroupsSecurity

/-! # Removing an independent test by repetition on the same input -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CleanTrials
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
open StableCharge (Valid)
open UniformCharge (independent)
open ExposedGroups (difference monotone)
open ReverseCube (interchange)

/-! ## Repeating an independent test of the same record -/

section
variable {X J : Type} [Fintype X] [Fintype J] [Nonempty J]
variable (R : ProbComp X) (w : J → X → ℝ)
local notation "Prob" => X → ℝ

noncomputable def gap (f : Prob) := expectation R f - 𝔼 x, f x

noncomputable def rate (x : X) := 𝔼 i, w i x

noncomputable def leftOver (t : ℕ) (x : X) := (1 - rate w x)^t

def Extend (A : ℕ → (Prob) → Prop) :=
  ∀ i f, A i f → ∀ j, A (i+1) (fun x ↦ f x * (1-w j x))

def Comparison (A : ℕ → (Prob) → Prop) (t : ℕ) (ε : ℝ) :=
  ∀ i, i < t → ∀ f, A i f → |gap R (fun x ↦ f x * rate w x)| ≤ ε

theorem constant [Nonempty X] : gap R (fun _ ↦ 1) = 0 := by
  simp only [gap,expectation_const,Finset.expect_const Finset.univ_nonempty,sub_self]

theorem difference (f g : Prob) :
    gap R (fun x ↦ f x - g x) = gap R f - gap R g := by
  rw [gap,gap,gap,SquaredBias.expectation_sub,Finset.expect_sub_distrib]
  ring

omit [Nonempty J] in
theorem mix (f : J → X → ℝ) : gap R (fun x ↦ 𝔼 i, f i x) = 𝔼 i, gap R (f i) := by
  rw [gap,interchange,Finset.expect_comm]
  simp only [gap,Finset.expect_sub_distrib]

theorem step (f : Prob) (n : ℕ) :
    gap R f - gap R (fun x ↦ f x * leftOver w (n+1) x) =
      gap R (fun x ↦ f x * rate w x) +
        𝔼 i, (gap R (fun x ↦ f x * (1-w i x)) -
          gap R (fun x ↦ f x * (1-w i x) * leftOver w n x)) := by
  rw [Finset.expect_sub_distrib,← mix,← mix]
  have he (x : X) :
      (𝔼 i, f x * (1-w i x)) = f x - f x * rate w x := by
    rw [← Finset.mul_expect,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
      rate,mul_sub,mul_one]
  have ht (x : X) : (𝔼 i, f x * (1-w i x) * leftOver w n x) = f x * leftOver w (n+1) x := by
    rw [← Finset.expect_mul,he,leftOver,leftOver,pow_succ]
    ring
  simp only [he,ht,difference]
  ring

theorem repeated {A : ℕ → (Prob) → Prop} (ha : Extend w A)
    {t : ℕ} {ε : ℝ} (hc : Comparison R w A t ε)
    {r n : ℕ} {f : Prob} (hf : A r f) (hn : r+n ≤ t) :
    |gap R f - gap R (fun x ↦ f x * leftOver w n x)| ≤ n * ε := by
  induction n generalizing r f with
  | zero => simp [leftOver]
  | succ n ih =>
    rw [step R w f n,Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
    refine (abs_add_le _ _).trans <| add_le_add (hc _ (by omega) f hf) ?_
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
      fun i _ ↦ ih (ha _ _ hf i) (by omega))

end

/-! ## Recovering the full comparison from the mass missed on uniform inputs -/

section
variable {X J : Type} [Fintype X] [Fintype J] [Nonempty J]
variable (R : ProbComp X) (w : J → X → ℝ)
local notation "Prob" => X → ℝ

def Valid := ∀ i x, 0 ≤ w i x ∧ w i x ≤ 1

omit [Fintype X] in
theorem interval (hw : Valid w) (x : X) : 0 ≤ rate w x ∧ rate w x ≤ 1 :=
  ⟨Finset.expect_nonneg (fun i _ ↦ (hw i x).1),
    Finset.expect_le Finset.univ_nonempty (fun i _ ↦ (hw i x).2)⟩

omit [Fintype X] in
theorem decay (hw : Valid w) (t : ℕ) (x : X) {d : ℝ} (hd : 0 < d)
    (hx : d ≤ t * rate w x) : leftOver w t x ≤ 1/d := by
  obtain ⟨h₁,h₂⟩ := interval w hw x
  rw [leftOver,le_div_iff₀ hd]
  calc
    _ ≤ (1-rate w x)^t * (1+rate w x)^t :=
      mul_le_mul_of_nonneg_left (hx.trans ((le_add_of_nonneg_left zero_le_one).trans
        (one_add_mul_le_pow (by linarith) _))) (pow_nonneg (sub_nonneg.mpr h₂) _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr h₂) (by positivity))
        (by nlinarith [sq_nonneg (rate w x)])

theorem uniform [Nonempty X] (hw : Valid w) (t : ℕ) (good : X → Prop)
    {d : ℝ} (hd : 0 < d) (hx : ∀ x, good x → d ≤ t * rate w x) :
    (𝔼 x, leftOver w t x) ≤ 1/d + 𝔼 x, if good x then 0 else 1 := by
  rw [← Finset.expect_const (ι := X) Finset.univ_nonempty (1/d),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  by_cases h : good x
  · rw [ite_eq_left h,add_zero]
    exact decay w hw _ _ hd (hx x h)
  rw [ite_eq_right h,leftOver]
  have hi := interval w hw x
  exact (pow_le_one₀ (sub_nonneg.mpr hi.2) (sub_le_self _ hi.1)).trans
    (le_add_of_nonneg_left (by positivity))

/-- Applying the comparison to the constant test also bounds the mass
of real inputs for which none of the trials succeed. -/
theorem restore [Nonempty X] {A : ℕ → (Prob) → Prop} (ha : Extend w A)
    {t : ℕ} {ε : ℝ} (hc : Comparison R w A t ε)
    (hw : Valid w) (h₁ : A 0 (fun _ ↦ 1))
    {f : Prob} (hf : A 0 f) (hp : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |gap R f| ≤ 2 * (t * ε) + 𝔼 x, leftOver w t x := by
  let m (x : X) := f x * leftOver w t x
  have hl (x : X) : 0 ≤ leftOver w t x :=
    pow_nonneg (sub_nonneg.mpr (interval w hw x).2) _
  have hm (x : X) : 0 ≤ m x := mul_nonneg (hp x).1 (hl x)
  have hh (x : X) : m x ≤ leftOver w t x := mul_le_of_le_one_left (hl x) (hp x).2
  have hr : 0 ≤ expectation R m := by
    rw [← expectation_const R 0]
    exact monotone _ hm
  have hc' := repeated R w ha hc h₁ (show 0+t ≤ t by omega)
  simp only [one_mul,constant,zero_sub,abs_neg] at hc'
  rw [gap] at hc'
  have hu := (abs_le.mp hc').2
  have hv : 0 ≤ (t:ℝ) * ε := (abs_nonneg _).trans hc'
  have hgap : |gap R m| ≤ (t:ℝ)*ε + 𝔼 x, leftOver w t x := by
    have hl' := Finset.expect_le_expect (s := Finset.univ) fun x _ ↦ hh x
    have hn' := Finset.expect_nonneg (s := Finset.univ) fun x _ ↦ hm x
    have he := monotone R hh
    rw [gap,abs_le]
    constructor <;> linarith
  have he : |gap R f - gap R m| ≤ t*ε :=
    repeated R w ha hc hf (show 0+t ≤ t by omega)
  linarith [abs_sub_abs_le_abs_sub (gap R f) (gap R m)]

end

end FormalProof4FHE.LWE.GSWOneCircular.CleanTrials
