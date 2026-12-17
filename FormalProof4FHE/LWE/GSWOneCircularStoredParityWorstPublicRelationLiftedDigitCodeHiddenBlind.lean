import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenColumn

/-! # False acceptance of a partial kernel answer on a uniform column -/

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

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
local notation "targets" => ($ᵗ (Fin D → R))

open Correction.Affine.Digits.Feedback (Plan delta)
open FormalProof4FHE.BlockBinary

open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto TFHE.NoiseBounds
local notation "V" => Fin N → R
local notation "U" => Fin (size k - 1)
local notation "A0" => Matrix U (Fin N) R
local notation "Challenge" => A0 × (Fin N → R)
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "smallErr" => ProbComp.sampleIID N chi
local notation "smallLWE" => binary (size k - 1) N chi
local notation "blanks" => ($ᵗ (Fin N → R))

noncomputable def windowCost : ℝ := (2*((N * narrowPrecision k : ℕ):ℝ)+1)/modulus k

theorem hidden_window (a : R) :
    expectation ($ᵗ R) (fun z ↦ if Dual.mag (z-a) ≤ N * narrowPrecision k then (1:ℝ) else 0) ≤
      windowCost k := by
  have h := GSWQuadraticPreimageRowSupport.card_verification_window_le (N * narrowPrecision k) a
  rw [Fintype.card_subtype] at h
  rw [SquaredBias.expectation_uniform_eq_sum_div,ZMod.card]
  unfold Dual.mag windowCost
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k)) (r : Fin (dimension k) → ZMod (modulus k)) (f : Finder k)

noncomputable def checkGap (x : A0 × (Fin N → R)) : Bool :=
  let y := f (withheld k T r x)
  decide (y j = true ∧ Dual.mag ((x.2 - disclose k T r x.2) ⬝ᵥ binaryEmbed y) ≤
    N * narrowPrecision k)

theorem shifted_check (hj : j ∉ T) (A : A0) (b : V) :
    expectation ($ᵗ R) (fun z ↦ if checkGap k T j r f (A,b + Pi.single j z) then (1:ℝ) else 0)
      ≤ windowCost k := by
  let y := f (assembled k A (disclose k T r b))
  refine le_trans ?_ (hidden_window k (-((b - disclose k T r b) ⬝ᵥ binaryEmbed y)))
  apply Span.mono_E
  intro z
  have he : disclose k T r (b + Pi.single j z) = disclose k T r b := by
    funext i
    by_cases hi : i ∈ T
    · have h : i ≠ j := by rintro rfl; contradiction
      simp [disclose,hi,h]
    simp [disclose,hi]
  simp only [checkGap,withheld,he,decide_eq_true_eq]
  split
  next h =>
    have hy : y j = true := h.1
    have ha : ((b + Pi.single j z) - disclose k T r b) ⬝ᵥ binaryEmbed y =
        z - -((b - disclose k T r b) ⬝ᵥ binaryEmbed y) := by
      rw [add_sub_right_comm,add_dotProduct,single_dotProduct,sub_neg_eq_add,add_comm]
      simp [binaryEmbed,hy]
    rw [← ha,ite_eq_left h.2]
  split <;> norm_num

set_option maxHeartbeats 320000 in
theorem blind_check (hj : j ∉ T) (A : A0) :
    expectation blanks (fun b ↦ if checkGap k T j r f (A,b) then (1:ℝ) else 0) ≤
      windowCost k := by
  let F := fun b : V ↦ if checkGap k T j r f (A,b) then (1:ℝ) else 0
  have h (z : R) : expectation blanks F = expectation blanks (fun b ↦ F (b + Pi.single j z)) :=
    by
      rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
      exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight (Pi.single j z : V)) F).symm
  change expectation blanks F ≤ _
  rw [← expectation_const ($ᵗ R) (expectation blanks F)]
  conv_lhs => enter [2,z]; rw [h z]
  rw [swap ($ᵗ R) blanks (fun (z : R) (b : V) ↦ F (b + (Pi.single j z : V)))]
  rw [← expectation_const blanks (windowCost k)]
  apply Span.mono_E
  exact shifted_check k T j r f hj A

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
