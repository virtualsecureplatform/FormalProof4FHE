import FormalProof4FHE.LWE.GSWOneCircularRowResponseSelected

/-! # Adding matched changes to masks and responses -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RelativeMask
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open NativeAux (compressedView)

/-! ## Varying arbitrary additive directions without changing a fresh experiment -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "testLaw" => NativeHints.translated k

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Move" => Fin (dimension k) → G

def masks (H : G →+ Y) (A : Move) : Mask := Matrix.of fun i ↦ H (A i)

def move (H : G →+ Y) (A : Move) (w : G) : Obs := (masks k H A,H w)

noncomputable def localTest (H : G →+ Y) (D : offer) (z : Obs) (A : Move) (w : G) :=
  test k D (z + move k H A w)

omit [Fintype G] in
theorem response (H : G →+ Y) (A : Move) (s : Ks) :
    binaryEmbed s ᵥ* masks k H A = H (binarySubsetSum A s) := by
  rw [masks,← HelperEntropy.subset_eq]
  simp [binarySubsetSum,map_sum,apply_ite H]

omit [Fintype G] in
theorem preserve (H : G →+ Y) (D : offer) (s : Ks) (z : Obs) (u : G) (A : Move) :
    score (testLaw s (z + move k H A (u + binarySubsetSum A s))) D =
    score (testLaw s (z + (0,H u))) D := by
  rw [PairBalance.eval,PairBalance.eval]
  refine Fintype.expect_equiv (Equiv.addRight (masks k H A)) _ _ fun B ↦ ?_
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  apply congrArg (test k D)
  apply Prod.ext
  · simp only [Equiv.coe_addRight,move,Prod.fst_add,add_zero]
    abel
  · simp only [Equiv.coe_addRight,move,Prod.snd_add,map_add,vecMul_add,response]
    abel

end

/-! ## Averaging a comparison over a hidden choice of row translations -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "idx" => atRoot k
local notation "testLaw" => NativeHints.translated k

local notation "Y" => Affine.Body k

variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Move" => Fin (dimension k) → G

local notation "assign" => Bits (dimension k) → HelperEntropy.Observation k
local notation "sample" => NativeAux.draw k

def Close (hk : idx ≤ k) (D : offer) (ε : ℝ) :=
  ∀ z : assign, (𝔼 s, |score (testLaw s (z s)) D -
      score (compressedView k hk s (z s)) D|) ≤ ε

noncomputable def averaged (hk : idx ≤ k) (H : G →+ Y) (D : offer) (s : Ks) (z : Obs) (u : G) :=
  𝔼 A, score (compressedView k hk s (z + move k H A (u + binarySubsetSum A s))) D

theorem replacement (hk : idx ≤ k) (H : G →+ Y) (D : offer) {ε : ℝ} (hc : Close k hk D ε)
    (z : assign) (u : (Ks) → G) :
    (𝔼 s, |score (testLaw s (z s + (0,H (u s)))) D -
      averaged k hk H D s (z s) (u s)|) ≤ ε := by
  let V := fun s (A : Move) ↦ z s + move k H A (u s + binarySubsetSum A s)
  have he (s : Ks) : |score (testLaw s (z s + (0,H (u s)))) D -
      averaged k hk H D s (z s) (u s)| ≤
      𝔼 A, |score (testLaw s (V s A)) D - score (compressedView k hk s (V s A)) D| := by
    simp only [V,preserve,averaged]
    refine le_trans ?_ (Finset.abs_expect_le _ _)
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  refine (Finset.expect_le_expect (fun s _ ↦ he s)).trans ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun A _ ↦ hc (fun s ↦ V s A)

theorem draw (hk : idx ≤ k) (H : G →+ Y) (D : offer) (s : Ks) (z : Obs) (u : G) :
    averaged k hk H D s z u = expectation (sample hk)
      (fun X ↦ RowAverages.profile (localTest k H D (X s + z)) s u) := by
  simp only [averaged,compressedView,score,localTest,RowAverages.profile,test,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,PartialSearch.event,expectation_pure,add_assoc]
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]

end

end FormalProof4FHE.LWE.GSWOneCircular.RelativeMask
