import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackDegree
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotNearGame

/-! # Low binary degree certificates for partial recovery under signal changes -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "TSet" => Finset (Fin N)
local notation "Depth" => Fin (depth k)

variable (T : Finset (Fin (dimension k))) (ht : T.card + depth k ≤ size k)

open Correction.Affine.Digits.Feedback

noncomputable def matchesOff (f : Guess k) (v : Y) (j : Fin N)
    (H : HType) (E : AType) (e : Body k) (C : CType) (t : Secret k) : Secret k → Bool :=
  fun u ↦ decide (agreesOff k T (answerAt k f v j H E e (sig u) C) t)

theorem matches_mass (f : Guess k) (v : Y) (j : Fin N)
    (H : HType) (E : AType) (e : Body k) (C : CType) (t : Secret k) :
    Degree.mass (matchesOff k T f v j H E e C t) =
      (nearCopies k T f v j H E e C t : ℝ) / Q^2 := by
  rw [Degree.mass,Fintype.expect_eq_sum_div_card]
  change _ / Dcard = _
  rw [size_identity]
  simp only [Degree.bit,matchesOff,decide_eq_true_eq,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,nearCopies]

theorem certificate_copies (f : Guess k) (v : Y) (j : Fin N)
    (H : HType) (E : AType) (e : Body k) (C : CType) (t : Secret k) (r : ℕ)
    (hc : Degree.Certificate (r * Fintype.card (Y)) (matchesOff k T f v j H E e C t)) :
    Q ≤ (r:ℝ) * nearCopies k T f v j H E e C t := by
  have h := Degree.lower _ _ hc
  rw [matches_mass,Nat.cast_mul] at h
  field_simp at h
  exact h

def certified (f : Guess k) (v : Y) (j : Fin N) (r : ℕ) :=
  ∀ H E e C (t : Secret k), t j = true → imageOf k C t = 0 →
    answerAt k f v j H E e (sig t) C = t →
    Degree.Certificate (r * Fintype.card (Y)) (matchesOff k T f v j H E e C t)

theorem certified_zero (f : Guess k) (v : Y) (j : Fin N) (r : ℕ)
    (hc : certified k T f v j r) : jointMean k (fewNear k T f v j r) = 0 := by
  have hz (H E e C B) : fewNear k T f v j r H E e C B = 0 := by
    unfold fewNear
    split
    next h =>
      split
      next he =>
        have ht := (Classical.choose_spec h).1
        have hn : answerAt k f v j H E e (sig (Classical.choose h)) C ≠ Classical.choose h :=
          fun ha ↦ (not_le.mpr he) (certificate_copies k T f v j H E e C _
            r (hc H E e C _ ht.1 ht.2.1 ha))
        simp only [trueWin,dite_eq_left h,ite_eq_right hn]
      rfl
    rfl
  simp only [jointMean,average,hz,expectation_const]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
