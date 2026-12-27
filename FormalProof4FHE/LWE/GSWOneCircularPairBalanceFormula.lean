import FormalProof4FHE.LWE.GSWOneCircularPairMarginalSecurity

/-! # An exact expansion of the fresh advantage using one mask row -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairBalance
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open NativePublic (rowMask row_phase)
open PairMarginal (value write)
open Extrapolate (score)

/-! ## An exact cancellation criterion at a pivot -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

def position (p : I) (w : Y) (s : Ks) : Obs :=
  (rowMask p w,if s p then w else 0)

noncomputable def test (D : offer) (X : Obs) := Pr[= true | D (save X)].toReal

noncomputable def average (D : offer) (p : I) (a : Bool) (X : Obs) :=
  if a then 𝔼 u, value k D p X u (X.2-X.1 p) else 𝔼 v, value k D p X X.2 v

theorem insert (p : I) (w : Y) (s : Ks) (X : Obs) :
    X + position k p w s =
      write k p X (X.2+(if s p then w else 0)) (X.2-X.1 p-(if s p then 0 else w)) := by
  refine Prod.ext (PairMarginal.mask_eq k p w X _ _ ?_).symm rfl
  cases h : s p <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> abel

theorem mean (D : offer) (p : I) (s : Ks) (X : Obs) :
    (𝔼 w, test k D (X + position k p w s)) = average k D p (s p) X := by
  simp only [test,PairBalance.insert,average]
  cases h : s p
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    exact Fintype.expect_equiv (Equiv.subLeft (X.2-X.1 p)) _ _ (fun _ ↦ rfl)
  simp only [ite_true,sub_zero]
  exact Fintype.expect_equiv (Equiv.addLeft X.2) _ _ (fun _ ↦ rfl)

end

/-! ## Averaging a whole mask row without changing the phase -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)

theorem commute (F : Y → Y → ℝ) :
    (expectation Noise (fun e ↦ 𝔼 w, F e w)) = 𝔼 w, expectation Noise (fun e ↦ F e w) := by
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]

theorem eval (D : offer) (s : Ks) (z : Obs) :
    score (testLaw s z) D =
      𝔼 A, expectation Noise fun e ↦ test k D ((A,binaryEmbed s ᵥ* A + e) + z) := by
  simp only [score,NativeHints.translated,Tangent.Twin.fixed,test,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem preserve (D : offer) (s : Ks) (p : I) (z : Obs) (w : Y) :
    score (testLaw s (z + position k p w s)) D = score (testLaw s z) D := by
  rw [eval,eval]
  refine Fintype.expect_equiv (Equiv.addRight (rowMask p w)) _ _ fun A ↦ ?_
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  apply congrArg (test k D)
  rw [add_comm z,← add_assoc]
  simp only [position,Equiv.coe_addRight,Prod.mk_add_mk,vecMul_add,row_phase]
  rw [add_right_comm (binaryEmbed s ᵥ* A) e]

theorem identity (D : offer) (s : Ks) (p : I) (z : Obs) :
    score (testLaw s z) D =
      𝔼 A, expectation Noise fun e ↦ average k D p (s p) ((A,binaryEmbed s ᵥ* A + e) + z) := by
  simp_rw [← mean k D p s,add_assoc,commute]
  rw [Finset.expect_comm]
  simp_rw [← eval, preserve]
  exact (Finset.expect_const Finset.univ_nonempty _).symm

end

/-! ## Evaluating each source key through its own chosen row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "I" => Fin (dimension k)

local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)

def offset (s : Ks) : Obs := (0,sig s)

theorem offset_score (D : offer) (s : Ks) :
    score (SimultaneousKeys.actual k s) D = score (testLaw s (offset k s)) D := by
  have he : PairTranslation.Legal k s (offset k s) := by
    simp [PairTranslation.Legal,offset]
  unfold score
  rw [probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (PairTranslation.law_eq k s _ he) D)]

noncomputable def residual (D : offer) (p : I) (s : Ks) (X : Obs) :=
  average k D p (s p) (X + offset k s) - average k D p (s p) X

theorem component (D : offer) (p : I) (s : Ks) :
    score (SimultaneousKeys.actual k s) D - score (testLaw s 0) D =
      𝔼 A, expectation Noise fun e ↦ residual k D p s (A,binaryEmbed s ᵥ* A + e) := by
  rw [offset_score,identity k D s p,identity k D s p,← Finset.expect_sub_distrib]
  simp only [residual,add_zero,expectation,mul_sub,Finset.sum_sub_distrib]

theorem formula (D : offer) (p : Ks → I) :
    score realView D - score zeroView D =
      𝔼 s, 𝔼 A, expectation Noise fun e ↦ residual k D (p s) s (A,binaryEmbed s ᵥ* A + e) := by
  rw [ZeroResponse.source_eq,ZeroResponse.zero_eq,← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun s _ ↦ component k D (p s) s

end

end FormalProof4FHE.LWE.GSWOneCircular.PairBalance
