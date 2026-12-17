import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityPacked
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # List decoding a parity of any completable partial secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

open IntervalCover.Circuit.Gates.Validation (vote_size vote_bound votePoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Disclosure.Selective.Counts
open FormalProof4FHE.BlockBinary
open Filter
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "Mat" => Matrix (Fin (scale k)) (Fin N) R
local notation "U" => Secret k
local notation "draw" => ($ᵗ Mat)

open Disclosure.Selective
open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Digits.Feedback (Plan)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
local notation "CType" => Matrix (Fin N) (Fin (size k)) R
local notation "Q" => (Fintype.card (Fin (size k) → R) : ℝ)
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "AType" => Matrix (Fin N) (Fin (count k)) R
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

abbrev Test (i : ℕ) :=
  Matrix (Fin (dimension i)) (Fin (size i)) (ZMod (modulus i)) → Secret i → Bool

def affordable (g : Test k) (b : ℕ) :=
  ∀ x, Builds (codeWires k) {fun C ↦ g C x} b

variable (p : ℕ) (g : Test k)
local notation "m₀" => Query.depth p k
local notation "AT" => Tape N m₀
local notation "LT" => Tape 1 m₀

def partialHeavy (C : CType) :=
  ∃ y : U, completable k T j C y ∧ 1 ≤ (k:ℝ)^p * bias y (g C)

noncomputable def partialRate :=
  hiddenMean k T fun C ↦ if partialHeavy k T j p g C then (1:ℝ) else 0

noncomputable def attempt (a : AT) (l : LT) : Finder k :=
  fun C ↦ decode (g C) a l

theorem attempt_cost (B : Polynomial ℕ) (hg : affordable k g (B.eval k)) (a : AT) (l : LT) :
    SmallFinder k (attempt k p g a l) ((votePoly p B).eval k) := by
  intro i
  apply Builds.budget _ (vote_bound p k B)
  exact vote_size false (fun C j ↦ xor (points l j 0)
    (g C (Parity.combine (axis i) (points a j))))
    (fun j ↦ combine (hg (Parity.combine (axis i) (points a j)))
      (.constant _ (points l j 0)) (fun z b ↦ xor b z))

theorem partial_bound (hk : 1 ≤ k) (C : CType) :
    (if partialHeavy k T j p g C then (1:ℝ) else 0) ≤
      2 * (𝔼 a : AT, ∑ l : LT,
        if completable k T j C (attempt k p g a l C) then (1:ℝ) else 0) := by
  split
  next h =>
    obtain ⟨y,hy,hb⟩ := h
    refine (list_bound m₀ _ (by positivity) y (g C) hb (grid_size k p hk)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.expect_le_expect
    intro a _
    apply Finset.sum_le_sum
    intro l _
    split
    next he =>
      rw [he] at hy
      exact le_of_eq (ite_eq_left hy).symm
    split <;> norm_num
  apply mul_nonneg (by norm_num)
  exact Finset.expect_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem partial_uniform_bound (hk : 1 ≤ k) (B : Polynomial ℕ)
    (hg : affordable k g (B.eval k)) {ε : ℝ}
    (hu : ∀ f, SmallFinder k f ((votePoly p B).eval k) → compatibleRate k T j f ≤ ε) :
    partialRate k T j p g ≤ (((Query.poly p).eval k : ℕ) : ℝ) * ε := by
  let J := fun (a : AT) (l : LT) (C : CType) ↦
    if completable k T j C (attempt k p g a l C) then (1:ℝ) else 0
  have he (a : AT) : hiddenMean k T (fun C ↦ ∑ l, J a l C) ≤ (Fintype.card (LT) : ℝ) * ε := by
    rw [hidden_sum k T _ (J a)]
    refine (Finset.sum_le_sum (fun l _ ↦ hu _ (attempt_cost k p g B hg a l))).trans ?_
    simp
  have hn : 0 ≤ ε := by
    refine le_trans ?_ (hu _ (attempt_cost k p g B hg (Classical.arbitrary _) (Classical.arbitrary _)))
    rw [← hidden_const k T 0]
    apply hidden_mono
    intro C
    split <;> norm_num
  refine (hidden_mono k T (partial_bound k T j p g hk)).trans ?_
  rw [hidden_factor]
  simp only [Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div]
  rw [swap_hidden k T _ (fun C a ↦ ∑ l, J a l C)]
  refine (mul_le_mul_of_nonneg_left (Span.mono_E _ (fun a ↦ he a))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [expectation_const,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  have hc : Fintype.card (LT) = 2^m₀ * 2 := by simp [Tape,Prediction.Bits]
  rw [hc]
  have hh := Query.depth_upper p k
  exact_mod_cast (show 2 * (2^m₀ * 2) ≤ (Query.poly p).eval k by omega)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
