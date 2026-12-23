import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenTail

/-! # Collision rates on and off the disclosed rows -/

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

local notation "Rtail" => (U → R)
local notation "Qt" => (Fintype.card Rtail : ℝ)
variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

noncomputable def coincides (t u : Secret k) (C : CType) : ℝ :=
  if imageOf k C t = imageOf k C u then 1 else 0

theorem tail_dominates (t u : Secret k) (r : V) (x : A0 × (Fin N → R)) :
    coincides k t u (withheld k T r x) ≤ tailHit k t u x.1 := by
  unfold coincides tailHit
  split
  next h =>
    have he : x.1 *ᵥ binaryEmbed t = x.1 *ᵥ binaryEmbed u := by
      funext a
      have hu := congrFun h (columnOrder k (some a))
      simpa only [withheld,imageOf,vecMul,mulVec,dotProduct,assembled_tail,mul_comm] using hu
    rw [ite_eq_left he]
  split <;> norm_num

theorem disclosed_collision (t u : Secret k) (hne : t ≠ u) :
    Q * hiddenMean k T (coincides k t u) ≤ modulus k := by
  have he : hiddenMean k T (coincides k t u) ≤ expectation ($ᵗ A0) (tailHit k t u) := by
    conv_rhs => rw [← expectation_const blanks (expectation ($ᵗ A0) (tailHit k t u))]
    apply Span.mono_E
    intro r
    refine (Span.mono_E _ (tail_dominates k T t u r)).trans_eq ?_
    simp only [LearningWithErrors.distr,binary,embeddedBatchProblem,Span.bind_E,
      expectation_pure,expectation_const]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Q)).trans_eq ?_
  rw [mask_card,mul_assoc,tail_probability k t u hne,mul_one]

theorem shifted_collision (t u : Secret k) (i : Fin N) (hi : i ∉ T)
    (ht : t i = true) (hu : u i = false) :
    Q * hiddenMean k T (coincides k t u) = 1 := by
  have he (C : CType) : (∑ w : Y, coincides k t u (restoreRow k w i C)) = 1 := by
    have hx (w : Y) : imageOf k C t + w = imageOf k C u ↔
        w = imageOf k C u - imageOf k C t := by rw [add_comm,eq_sub_iff_add_eq]
    simp only [coincides,restoreRow,image_adjust,ht,hu,ite_true,Bool.false_eq_true,
      ite_false,hx,Finset.sum_ite_eq',Finset.mem_univ]
  have h := hidden_sum k T Finset.univ (fun w C ↦ coincides k t u (restoreRow k w i C))
  simp only [he,hidden_const,hidden_shift k T i hi,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at h
  exact h.symm

theorem outside_collision (t u : Secret k) (h : ¬ agreesOff k T t u) :
    Q * hiddenMean k T (coincides k t u) = 1 := by
  unfold agreesOff at h
  push Not at h
  obtain ⟨i,hi,hn⟩ := h
  cases ht : t i <;> cases hu : u i <;> simp [ht,hu] at hn
  · have he : coincides k t u = coincides k u t := by
      funext C
      simp only [coincides,eq_comm (a := imageOf k C t)]
    rw [he]
    exact shifted_collision k T u t i hi hu ht
  exact shifted_collision k T t u i hi ht hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
