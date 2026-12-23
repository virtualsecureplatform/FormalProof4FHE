import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitAligned

/-! # Transferring recovery to a batch with only the high quadratic contributions -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

variable (f : Guess k)

set_option maxHeartbeats 500000 in
theorem erase_low (s : Secret k) (A : AType) :
    |(expectation err fun e ↦
       if putSignal k f s (save (A,binaryEmbed s ᵥ* A + e)) = s then (1:ℝ) else 0) -
     (expectation err fun e ↦
       if aligned k f s (save (A + (Correction.Affine.genuine k).1,
         binaryEmbed s ᵥ* (A + (Correction.Affine.genuine k).1) + e)) = s
         then (1:ℝ) else 0)| ≤ overhead M k := by
  let K : Body k → ProbComp Bool := fun y ↦ pure (decide (f (save (A,y)) = s))
  let b := binaryEmbed s ᵥ* (A + (Correction.Affine.genuine k).1) + residual k s
  have hh := Correction.Affine.Lossy.flood (wideRadius k) (retries k) (2^cutoff k)
    b (discarded k s) (discarded_small k s) K
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans hh
  simp only [PartialSearch.event,K,output,decide_eq_true_eq] at ht
  have h₁ (e : Body k) : binaryEmbed s ᵥ* A + e + sig s = b + discarded k s + e := by
    unfold b
    rw [decompose,vecMul_add]
    abel
  have h₂ (e : Body k) : binaryEmbed s ᵥ* (A + (Correction.Affine.genuine k).1) + e +
      residual k s = b + e := add_right_comm _ _ _
  simp only [put_save,aligned_save,add_sub_cancel_right,h₁,h₂]
  refine ht.trans ?_
  unfold overhead Reduction.loss
  have h : 2 ^ cutoff k ≤ narrowPrecision k + GSWOneCircular.weight k := Nat.le_add_left _ _
  gcongr

theorem align_bound (F : ∀ j, Guess j) :
    |wins k (F k) - linearRate k (aligned k (F k))| ≤ overhead M k := by
  rw [← native_linear k F,linear_average,linear_average]
  simp only [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    linearAt]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro s _
  let E := Equiv.addRight (Correction.Affine.genuine k).1
  have he (g : AType → ℝ) : (𝔼 A, g A) = 𝔼 A, g (E A) :=
    (Fintype.expect_equiv E _ _ fun _ ↦ rfl).symm
  conv_lhs => arg 1; rhs; rw [he]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun A _ ↦ erase_low k _ s A)

theorem transfer (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |wins j (F j) - packedRate j (aligned j (F j))|) := by
  have he := linear_transfer hl (queryPoly B) (fun j ↦ aligned j (F j))
    (fun j ↦ aligned_small j _ B (hf j))
  refine negligible_of_le ?_ (negligible_ofReal_add native_overhead_negligible he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact (abs_sub_le _ (linearRate j (aligned j (F j))) _).trans
    (add_le_add (align_bound j F) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
