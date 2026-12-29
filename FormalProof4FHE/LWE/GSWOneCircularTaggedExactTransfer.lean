import FormalProof4FHE.LWE.GSWOneCircularTaggedExactSampling

/-! # Separating a tagged response at the error precision -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TaggedExact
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

open FirstParity (given)

open NativePublic (bump)
open FixedBlock (fixed)

open ResponsePad (distance blind translated)

open FirstSample (put cut)
open Sketch (accept)

open DigitSlice (avg)

open CleanSample (tune changeAt)
open LowInnerProduct (reveal)

/-! ## Odd rescaling with the correction held fixed -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "W" => width k
local notation "V" => Fin d → ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "tag" s:arg => Z s c
local notation "form" s:arg a:arg => binaryEmbed s ⬝ᵥ a
local notation "updated" s:arg => table χ Z (insert c T) s
local notation "now" s:arg => table χ Z T s
local notation "rate" B:arg => (((2*B+1:ℕ):ℝ))⁻¹

theorem recenter (z h : R) (F : Test) (X : Tr) :
    changeAt c h (translated c z F) X = changeAt c h F (X + bump c z) := by
  simp only [CleanSample.average,translated]
  congr 1
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  rw [add_right_comm]

noncomputable def diff (η : ProbComp R) (s : Ks) (h : R) (F : Test) :=
  score (now s) (ask Z c η s F) - score (now s) (ask Z c η s (blind h c F))

theorem formula_diff (η : ProbComp R) (s : Ks) (h : R) (F : Test) :
    diff χ Z T c η s h F =
      expectation (now s) fun X ↦ expectation η fun e ↦
        𝔼 a : V, changeAt c h (translated c (tag s) F) (put c (cut c X) a (form s a + e)) := by
  simp only [recenter,ResponsePad.rotate]
  simp only [diff,asking,CleanSample.changeAt,
    Finset.expect_sub_distrib,SquaredBias.expectation_sub]

def reader (B : ℕ) (z : R) (F : Test) := translated c (-z) (tune c B (translated c z F))

theorem undo (B : ℕ) (z : R) (F : Test) :
    translated c z (reader c B z F) = tune c B (translated c z F) := by
  rw [reader,ResponsePad.add,add_neg_cancel]
  funext X
  rw [translated,show (bump c (0:R) : Tr) = 0 by simp [bump],add_zero]

theorem rescale {B r : ℕ} (hr : r < W) (hB : 2*B ≤ 2^r) {h : R} (hd : 2^(r+1) ∣ h)
    (he : ∀ e ∈ support χ, (mag e).natAbs ≤ B) (s : Ks) (F : Test) :
    diff χ Z T c χ s h (reader c B (tag s) F) =
      rate B * diff χ Z T c (pure 0) s h F := by
  rw [formula_diff,formula_diff,undo,← expectation_const_mul]
  refine congrArg (expectation _) (funext fun X ↦ ?_)
  rw [expectation_pure]
  refine (expectation_congr_on_support χ _ (fun _ ↦ _) ?_).trans (expectation_const χ _)
  exact fun e hy ↦ CleanSample.scale_at c _ _ hr hB hd (he e hy) _

theorem transfer (hc : c ∉ T) {B r : ℕ} (hr : r < W) (hB : 2*B ≤ 2^r)
    {h : R} (hd : 2^(r+1) ∣ h) (he : ∀ e ∈ support χ, (mag e).natAbs ≤ B) (s : Ks) (F : Test) :
    distance (updated s) h c F =
      ((2*B+1:ℕ):ℝ) * distance (now s) h c (reader c B (tag s) F) := by
  have ht := rescale χ Z T c hr hB hd he s F
  simp only [diff,noisy χ Z T c hc,exact_response] at ht
  rw [distance,distance,ht,abs_mul,abs_of_nonneg (show 0 ≤ rate B by positivity),
    ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

end

/-! ## Projecting the new response to its low bits -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "tag" s:arg => Z s c
local notation "form" s:arg a:arg => binaryEmbed s ⬝ᵥ a
local notation "post" a:arg y:arg F:arg => ExactSample.replace c F a y
local notation "updated" s:arg => table χ Z (insert c T) s
local notation "now" s:arg => table χ Z T s

noncomputable def exposed (s : Ks) (F : Test) (l : ℕ) :=
  𝔼 a : V, avg k l (fun y ↦ score (now s) (post a y F)) (form s a)

theorem original (s : Ks) (F : Test) (l : ℕ) :
    exposed χ Z ∅ c s F l = reveal χ Z (ExactSample.replace c F) s l := by
  simp only [exposed,empty,reveal]
  rfl

theorem overwritten (s : Ks) (F : Test) (l : ℕ) (e : R) (hd : 2^l ∣ e+tag s) (X : Tr) (a : V) :
    accept (blind (2^l) c F (put c (cut c X) a (form s a + e + tag s))) =
      𝔼 u : R, accept (ExactSample.replace c F a (form s a + 2^l*u) X) := by
  simp only [blind,Color.mix,translated,ResponsePad.rotate,ExactSample.replace,Function.comp_apply,
    Sketch.accept,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  obtain ⟨b,hb⟩ := hd
  refine Fintype.expect_equiv (Equiv.addLeft b) _ _ fun u ↦ ?_
  rw [add_assoc (form s a) e,hb,Equiv.coe_addLeft,mul_add,add_assoc]

theorem pooled (η : ProbComp R) (s : Ks) (F : Test) (l : ℕ)
    (hd : ∀ e ∈ support η, 2^l ∣ e+tag s) :
    score (now s) (ask Z c η s (blind (2^l) c F)) = exposed χ Z T c s F l := by
  rw [asking,exposed]
  simp only [avg,score,PartialSearch.event,← HelperEntropy.exchange (now s)]
  refine congrArg (expectation (now s)) (funext fun X ↦ ?_)
  refine (expectation_congr_on_support η _ (fun _ ↦ _) ?_).trans (expectation_const η _)
  exact fun e he ↦ Finset.expect_congr rfl fun a _ ↦ overwritten Z c s F l e (hd e he) X a

theorem high (s : Ks) (F : Test) (l : ℕ) (hd : 2^l ∣ tag s) :
    score (updated s) (blind (2^l) c F) = exposed χ Z T c s F l := by
  rw [← exact_response]
  apply pooled
  simpa using hd

theorem start (s : Ks) (F : Test) :
    reveal χ Z (ExactSample.replace c F) s 0 = score (given χ Z s) (blind 1 c F) := by
  have ht := pooled χ Z ∅ c χ s F 0 (by simp)
  rw [noisy χ Z ∅ c (by simp),empty,pow_zero,original] at ht
  exact ht.symm

end

end FormalProof4FHE.LWE.GSWOneCircular.TaggedExact
