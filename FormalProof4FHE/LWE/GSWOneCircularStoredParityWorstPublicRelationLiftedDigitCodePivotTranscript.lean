import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotHidden

/-! # Compiling the actual stored transcript for a fixed body shift -/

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

def answerAt (f : Guess k) (v : Y) (j : Fin N) (H : HType) (E : AType) (e z : Body k) :
    Finder k := fun C ↦ f (save (restoreRow k v j C * H + E, v ᵥ* H + e + z))

theorem answer_gates (f : Guess k) (v : Y) (j : Fin N) (H : HType) (E : AType) (e z : Body k)
    (P : Polynomial ℕ) (hf : Fits k f (P.eval k)) :
    SmallFinder k (answerAt k f v j H E e z) ((feedPoly+P).eval k) := by
  let T := adjust k (blank k) j v * H
  have he : decodeAt k allCols f id (fun _ ↦ T) (fun _ ↦ z) H E (v ᵥ* H + e) 0 (blank k) =
      answerAt k f v j H E e z := by
    funext C
    unfold decodeAt feed fill answerAt
    congr 2
    apply Prod.ext
    · have hm : restoreRow k v j C * H + E = C * H + E - T := by
        rw [restoreRow,Matrix.sub_mul]
        unfold T
        abel
      rw [hm]
      ext l m
      simp [Disclosure.Selective.mix]
    rw [show (binaryEmbed (blank k) ᵥ* C) = 0 from blank_image k C,zero_vecMul,zero_add]
    funext m
    simp [joinBody]
  rw [← he]
  exact decode_gates k allCols f id (fun _ ↦ T) (fun _ ↦ z) H E (v ᵥ* H + e)
    0 (blank k) P hf

abbrev KernelTrial := HType → AType → Body k → CType → CType → ℝ

noncomputable def jointMean (J : KernelTrial k) :=
  average k fun H E e ↦ expectation matrices fun C ↦ expectation matrices fun B ↦ J H E e C B

theorem joint_mono {J K : KernelTrial k} (h : ∀ H E e C B, J H E e C B ≤ K H E e C B) :
    jointMean k J ≤ jointMean k K :=
  Span.mono_E _ fun H ↦ Span.mono_E _ fun E ↦ Span.mono_E _ fun e ↦
    Span.mono_E _ fun C ↦ Span.mono_E _ fun B ↦ h H E e C B

theorem joint_add (J K : KernelTrial k) :
    jointMean k (J + K) = jointMean k J + jointMean k K := by
  simp only [jointMean,average,Pi.add_apply,expectation_add]

noncomputable def trueWin (f : Guess k) (v : Y) (j : Fin N) : KernelTrial k :=
  fun H E e C B ↦ if h : ∃! t, jointKernel k j C B t then
    let t := Classical.choose h
    if answerAt k f v j H E e (sig t) C = t then 1 else 0
  else 0

theorem true_law (f : Guess k) (v : Y) (j : Fin N) :
    kernelRate k f v j = jointMean k (trueWin k f v j) := by
  have he (C B) : kernelTest k f v j C B = average k (fun H E e ↦ trueWin k f v j H E e C B) := by
    unfold kernelTest trueWin
    split
    · simp only [responseAt,Affine.Lossy.check,PartialSearch.event,probOutput_pure,
        apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero,true_eq_decide_iff,
        answerAt,average]
      rfl
    simp only [average,expectation_const]
  unfold kernelRate
  simp_rw [show ∀ C, kernelTest k f v j C =
    fun B ↦ average k (fun H E e ↦ trueWin k f v j H E e C B) from fun C ↦ funext (he C)]
  unfold average jointMean
  simp_rw [swap matrices ($ᵗ HType),swap matrices Z,swap matrices err]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
