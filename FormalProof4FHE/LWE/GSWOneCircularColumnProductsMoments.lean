import FormalProof4FHE.LWE.GSWOneCircularProductLossProducts

/-! # Change in a sum of products of group tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ColumnProducts
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open FreshFactors (Separate Uses draw)
open ProductLoss (Load)
open SpareEvents (centeredAt)

/-! ## A nonnegative expansion over complete columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "mid" => NativePublic.run (fresh k)
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "factors" => J → I → HelperEntropy.Observation k → ProbComp Bool
local notation "groups" => J → I → Finset (Fin (count k))

noncomputable def priorAt (H : factors) (j : J) (i : I) := idealScore (H j i)

noncomputable def atKey (H : factors) (s : Ks) (v : Y) (j : J) (i : I) :=
  draw k s v (ac (H j i))

def Factors (F : Raw) (d : ℕ) (w : J → ℝ) (C : groups) (H : factors) :=
  (∀ j, 0 ≤ w j) ∧
  (∀ j, Separate k (C j)) ∧
  (∀ j i, Uses k (C j i) (ac (H j i))) ∧
  (∀ j i, (C j i).card ≤ d) ∧
  ∀ X, ac F X = ∑ j, w j * ∏ i, ac (H j i) X

variable {d : ℕ}

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem prior_positive (H : factors) (j : J) (i : I) : 0 ≤ priorAt k H j i := by
  rw [priorAt,UniformCover.average]
  exact Finset.expect_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

omit [DecidableEq I] in
theorem fair {F : Raw} {w : J → ℝ} {C : groups} {H : factors}
    (hf : Factors k F d w C H) : idealScore F = ProductLoss.score w (priorAt k H) := by
  obtain ⟨_,hc,hh,_,he⟩ := hf
  simp only [UniformCover.average,he,Finset.expect_sum_comm,← Finset.mul_expect,ProductLoss.score]
  apply Finset.sum_congr rfl
  intro j _
  have ht := FreshFactors.fair_product k (hc j) (fun i ↦ hh j i)
  simp only [priorAt,UniformCover.average,ht]

omit [DecidableEq I] in
theorem conditioned {F : Raw} {w : J → ℝ} {C : groups} {H : factors}
    (hf : Factors k F d w C H) (s : Ks) (v : Y) :
    mid s (0,v) F = ProductLoss.score w (atKey k H s v) := by
  obtain ⟨_,hc,hh,_,he⟩ := hf
  have ha : ac F = fun X ↦ ∑ j, w j * ∏ i, ac (H j i) X := funext he
  rw [← FreshFactors.ordinary k,ha,FreshFactors.linear,ProductLoss.score]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [FreshFactors.draw_scales k s v (w j) (fun X ↦ ∏ i, ac (H j i) X)]
  exact congrArg (w j * ·) (FreshFactors.fixed_product k s v (hc j) (fun i ↦ hh j i))

end

/-! ## The one-sided estimate without a bound on the number of terms -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cols" => Finset (Fin (count k))
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "phaseOf" => Bits (dimension k) → Affine.Body k

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
local notation "factors" => J → I → HelperEntropy.Observation k → ProbComp Bool
local notation "groups" => J → I → Finset (Fin (count k))
local notation "nBlocks" => (Fintype.card I : ℝ)

variable {m d : ℕ} {B : ℝ}
local notation "widthAt" d:arg => 8 * ((2:ℝ)^scale k)^d
local notation "charge" m:arg d:arg B:arg => (m:ℝ)^2 * (B * (8 * ((2:ℝ)^scale k)^d))

omit [DecidableEq I] in
theorem variation (hk : 1 ≤ k) {F : Raw} {w : J → ℝ} {C : groups} {H : factors}
    (hf : Factors k F d w C H) (V : phaseOf) (j : J) (i : I) :
    (∑ s, (priorAt k H j i - atKey k H s (V s) j i)^2) ≤
      (widthAt d) * priorAt k H j i := by
  have ht := FreshFactors.square k hk (C j i) (H j i) V (hf.2.2.1 j i)
  have hl : (widthAt (C j i).card) ≤ widthAt d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
      (hf.2.2.2.1 j i)) (by norm_num)
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right hl (prior_positive k H j i)))
  have he (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring
  exact Finset.sum_le_sum fun _ _ ↦ (he _ _).le

theorem lower (hk : 1 ≤ k) {F : Raw} {w : J → ℝ} {C : groups} {H : factors}
    (hf : Factors k F d w C H) (hb : Load w (priorAt k H) B) (V : phaseOf) :
    (∑ s, (max 0 (-centeredAt k s (V s) F))^2) ≤ charge nBlocks d B := by
  have hp : ProductLoss.score w (priorAt k H) ≤ 1 := by
    rw [← fair k hf,UniformCover.average]
    apply Finset.expect_le Finset.univ_nonempty
    intro X _
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  have hx (s : Ks) (j : J) (i : I) : 0 ≤ atKey k H s (V s) j i :=
    FreshFactors.positive k _ _ _ fun _ ↦ ENNReal.toReal_nonneg
  simp only [SpareEvents.centeredAt,neg_sub,fair k hf,conditioned k hf]
  exact ProductLoss.loss w (priorAt k H) hf.1 (prior_positive k H) (by positivity) hb hp
    (fun s ↦ atKey k H s (V s)) hx (variation k hk hf V)

def Expansion (F : Raw) (m d : ℕ) (B : ℝ) :=
  ∃ (I J : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype J)
    (w : J → ℝ) (C : J → I → Cols) (H : J → I → (Raw)),
    Fintype.card I ≤ m ∧ Factors k F d w C H ∧ Load w (priorAt k H) B

def Access (F : Raw) (m d : ℕ) (B : ℝ) :=
  Expansion k F m d B ∧ Expansion k (SpareColumns.reject k F) m d B

theorem loss (hk : 1 ≤ k) {F : Raw} (hb : 0 ≤ B) (hf : Expansion k F m d B) (V : phaseOf) :
    (∑ s, (max 0 (-centeredAt k s (V s) F))^2) ≤ charge m d B := by
  obtain ⟨I,J,_,_,_,w,C,H,hm,hh,hg⟩ := hf
  exact (lower k hk hh hg V).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _) (by positivity))

theorem square (hk : 1 ≤ k) {F : Raw} (hb : 0 ≤ B) (hf : Access k F m d B) (V : phaseOf) :
    (∑ s, centeredAt k s (V s) F ^ 2) ≤ 2 * (charge m d B) := by
  have ht (x : ℝ) : x ^ 2 = (max 0 (-x))^2 + (max 0 x)^2 := by
    rcases le_total x 0 with hl | hl
    · rw [max_eq_right (by linarith : 0 ≤ -x),max_eq_left hl]
      ring
    rw [max_eq_left (by linarith : -x ≤ 0),max_eq_right hl]
    ring
  have hr := loss k hk hb hf.2 V
  simp only [SpareEvents.reverse,neg_neg] at hr
  simp_rw [ht (centeredAt k _ _ F)]
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add (loss k hk hb hf.1 V) hr

end

end FormalProof4FHE.LWE.GSWOneCircular.ColumnProducts
