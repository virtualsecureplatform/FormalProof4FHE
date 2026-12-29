import FormalProof4FHE.LWE.GSWOneCircularPositiveSetSecurity

/-! # Second moments from two evaluations on one table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TableMoment
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open NativeMeasure (parity)
open Sketch (accept)
open FirstParity (given)
open NativeDiagonal (probe)
open NativeOrbit (jointly jointly_size)
open TableParity (Near)

/-! ## Two evaluations on one table and a fixed parity -/

section

variable {k d n : ℕ}
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "fee" a:arg => FirstMask.gates d n (width k) a
local notation "chi" s:arg x:arg => ((Parity.walsh s x:ℤ):ℝ)
local notation "half" => (1/2:ℝ)
local notation "twice" => 2 * ((width k:ℕ):ℝ)
variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

/-- Conditional scores in each branch, weighted by an arbitrary
Walsh character of the key. This includes the empty set. -/
noncomputable def correlation (x : Ks) (F : Test) :=
  𝔼 s, chi s x * (score (given χ Z s) F - score ideal F)

theorem exact (x : Ks) (F : Test) :
    correlation χ Z x F = -(twice) *
      (score (PackedTriangle.source χ Z) (TableParity.test F x) - score ideal (TableParity.test F x)) := by
  rw [neg_mul,← TableParity.reverse,← Finset.expect_sub_distrib,← Finset.expect_neg_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [NativeDiagonal.signs,FirstParity.correct_eq,FirstParity.correct_eq]
  split <;> ring

theorem parity_bound {a : ℕ} {δ : ℝ} (hn : Near χ Z (fee a) δ)
    (x : Ks) (F : Test) (hf : Mixture S F a) :
    |correlation χ Z x F| ≤ twice * δ := by
  rw [exact,abs_mul,abs_neg,abs_of_pos (TableParity.cost_nn k)]
  exact mul_le_mul_of_nonneg_left (hn _ (TableParity.pinned hf x)) (TableParity.cost_nn k).le

noncomputable def centered {X : Type} (F : X → ProbComp Bool) (Y : X) := accept (F Y) - half

theorem unit {X : Type} (F : X → ProbComp Bool) (Y : X) : |centered F Y| ≤ half := by
  have he : accept (F Y) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
      probOutput_le_one).trans_eq ENNReal.toReal_one⟩
  rw [centered,abs_le]
  exact ⟨by linarith [he.1],by linarith [he.2]⟩

theorem average {X : Type} [Fintype X] (P : ProbComp X) (F : X → ProbComp Bool) :
    expectation P (centered F) = score P F - half := by
  unfold centered
  simp only [SquaredBias.expectation_sub,expectation_const,score,PartialSearch.event]
  rfl

theorem product {X : Type} [Fintype X] (P : ProbComp X) (F G : X → ProbComp Bool) :
    expectation P (fun Y ↦ centered F Y * centered G Y) =
      score P (jointly F G) - half * score P F - half * score P G + half^2 := by
  have he (Y : X) : centered F Y * centered G Y =
      accept (jointly F G Y) - half * accept (F Y) - half * accept (G Y) + half^2 := by
    rw [NativeOrbit.agree,centered,centered]
    ring
  simp only [he,SquaredBias.expectation_sub,expectation_add,expectation_const,
    expectation_const_mul,score,PartialSearch.event]
  rfl
local notation "Law" => Bits d → ProbComp (BatchTranscript (ZMod (modulus k)) d n)

noncomputable def pair (P : Law) (x : Ks) (F G : Test) :=
  𝔼 s, chi s x * expectation (P s) (fun Y ↦ centered F Y * centered G Y)

theorem compare (x : Ks) (F G : Test) :
    pair (given χ Z) x F G - pair (fun _ ↦ ideal) x F G =
      correlation χ Z x (jointly F G) - half * correlation χ Z x F - half * correlation χ Z x G := by
  simp only [pair,correlation,Finset.mul_expect,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [product,product]
  ring

theorem grow {X : Type} {A : Signals X} {a b : ℕ} {F : X → ProbComp Bool}
    (hf : Mixture A F a) (h : a ≤ b) : Mixture A F b := by
  obtain ⟨ι,hι,p,f,hp,ht,hs,he⟩ := hf
  exact ⟨ι,hι,p,f,hp,ht,fun t ↦ (hs t).budget h,he⟩

theorem pair_bound {a : ℕ} {δ : ℝ} (hn : Near χ Z (fee (a+a+1)) δ)
    (x : Ks) {F G : Test} (hf : Mixture S F a) (hg : Mixture S G a) :
    |pair (given χ Z) x F G - pair (fun _ ↦ ideal) x F G| ≤ 2 * (twice * δ) := by
  rw [compare]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < half)]
  have hh := parity_bound χ Z hn x _ (jointly_size hf hg)
  have hu := parity_bound χ Z hn x _ (grow hf (by omega))
  have hv := parity_bound χ Z hn x _ (grow hg (by omega))
  linarith

end

/-! ## A second moment on a single shared table -/

section

variable {k d n : ℕ}
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "S" => batch (modulus k) d n (width k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "Tests" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "fee" a:arg => FirstMask.gates d n (width k) a
local notation "chi" s:arg x:arg => ((Parity.walsh s x:ℤ):ℝ)
local notation "half" => (1/2:ℝ)
local notation "twice" => 2 * ((width k:ℕ):ℝ)
variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "Law" => Bits d → ProbComp (BatchTranscript (ZMod (modulus k)) d n)
local notation "eps" => (1/4:ℝ)/(Fintype.card (Bits d):ℝ)

noncomputable def term (F : Tests) (s : Ks) (Y : Tr) :=
  probe s (fun x ↦ centered (F x) Y)

noncomputable def second (P : Law) (F : Tests) :=
  𝔼 s, expectation (P s) (fun Y ↦ (term F s Y)^2)

theorem term_sq (F : Tests) (s : Ks) (Y : Tr) :
    (term F s Y)^2 =
      𝔼 x, 𝔼 y, chi s (Parity.combine x y) * (centered (F x) Y * centered (F y) Y) := by
  rw [term,probe,sq,Finset.expect_mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
  rw [NativeBias.character]
  ring

theorem expansion (P : Law) (F : Tests) :
    second P F = 𝔼 x, 𝔼 y, pair P (Parity.combine x y) (F x) (F y) := by
  simp only [second,term_sq,HelperEntropy.exchange,expectation_const_mul,pair]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun x _ ↦ Finset.expect_comm _ _ _

theorem comparison {a : ℕ} {δ : ℝ} (hn : Near χ Z (fee (a+a+1)) δ)
    (F : Tests) (hf : ∀ x, Mixture S (F x) a) :
    |second (given χ Z) F - second (fun _ ↦ ideal) F| ≤ 2 * (twice * δ) := by
  rw [expansion,expansion]
  exact NativeBias.uniform_average _ _ fun x ↦ NativeBias.uniform_average _ _
    fun y ↦ pair_bound χ Z hn _ (hf x) (hf y)

theorem typical (F : Tests) (Y : Tr) :
    (𝔼 s, (term F s Y)^2) ≤ eps := by
  rw [Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold term
  rw [NativeDiagonal.parseval,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
  simpa only [sq_abs,show (half)^2 = (1/4:ℝ) by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) (unit (F x) Y) 2

theorem perfect (F : Tests) : second (fun _ ↦ ideal) F ≤ eps := by
  have he (s : Ks) :
      expectation ideal (fun Y ↦ (term F s Y)^2) = 𝔼 Y, (term F s Y)^2 := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [second]
  simp only [he]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun Y _ ↦ typical F Y

theorem small {a : ℕ} {δ : ℝ} (hn : Near χ Z (fee (a+a+1)) δ)
    (F : Tests) (hf : ∀ x, Mixture S (F x) a) :
    second (given χ Z) F ≤ eps + 2 * (twice * δ) := by
  have h := (le_abs_self _).trans (comparison χ Z hn F hf)
  linarith only [h,perfect F]

theorem probed (P : ProbComp Tr) (F : Tests) (s : Ks) :
    expectation P (term F s) = probe s (fun x ↦ score P (F x) - half) := by
  unfold term
  simp only [probe,HelperEntropy.exchange,expectation_const_mul,average]

theorem expectation_sq (P : Law) (F : Tests) :
    (𝔼 s, (probe s (fun x ↦ score (P s) (F x) - half))^2) ≤ second P F := by
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← probed]
  exact NativeOrbit.mean_square _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.TableMoment
