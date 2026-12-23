import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeTail

/-! # Approximate protocols with a variable number of communicated bits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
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

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


local notation "SpaceV" => EuclideanSpace ℝ (Secret k)
local notation "Dcard" => (Fintype.card (Secret k) : ℝ)

noncomputable def mismatch (J A : Panel k) :=
  expectation matrices fun C ↦
    ((Finset.univ.filter (fun t ↦ J C t ≠ A C t)).card : ℝ)

theorem power_count (J A : Panel k) (hj : BitPanel k J) (ha : BitPanel k A) :
    powerOf k (J-A) = mismatch k J A / Q := by
  unfold powerOf mismatch
  apply congrArg (fun x : ℝ ↦ x / Q)
  apply congrArg (expectation _)
  funext C
  rw [PiLp.norm_sq_eq_of_L2]
  trans ∑ t, if J C t ≠ A C t then (1:ℝ) else 0
  · apply Finset.sum_congr rfl
    intro t _
    change ‖J C t - A C t‖^2 = _
    rcases hj C t with h|h <;> rcases ha C t with g|g <;> norm_num [h,g]
  rw [← Finset.sum_filter]
  simp

noncomputable def protocolCost (f : Guess k) (A : Approximation k) (d : Context k → ℕ) :=
  contextMean k fun u ↦ 2^(d u) / Dcard + mismatch k (exactPanel k f u) (A u) / Q

theorem protocol_expense (f : Guess k) (A : Approximation k) (d : Context k → ℕ)
    (ha : ∀ u, BitPanel k (A u)) (hc : ∀ u, Communicates k (d u) (A u)) :
    expense k f A ≤ protocolCost k f A d := by
  apply context_le
  intro u
  rw [power_count k _ _ (exact_bit k f u) (ha u)]
  refine add_le_add ?_ le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast protocol_rank k (hc u)

theorem fresh_of_approximate_protocol (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (A : ∀ j, Approximation j) (d : ∀ j, Context j → ℕ)
    (ha : ∀ j u, BitPanel j (A j u)) (hc : ∀ j u, Communicates j (d j u) (A j u))
    (hs : negligible (fun j ↦ ENNReal.ofReal (protocolCost j (F j) (A j) (d j)))) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) :=
  fresh_of_paired hl B F hf (paired_of_approximation F A
    (negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
      (protocol_expense j _ _ _ (ha j) (hc j))) hs))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
