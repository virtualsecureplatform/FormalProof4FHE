import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenSparse

/-! # The remaining mask columns bound collisions even on the disclosed rows -/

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

def maskDelta (i : Fin N) (w : Rtail) : A0 :=
  Matrix.of fun a ↦ Pi.single i (w a)

theorem mask_mul (i : Fin N) (w : Rtail) (t : Secret k) :
    maskDelta k i w *ᵥ binaryEmbed t = if t i then w else 0 := by
  funext a
  change Pi.single i (w a) ⬝ᵥ binaryEmbed t = _
  rw [single_dotProduct]
  cases h : t i <;> simp [binaryEmbed,h]

noncomputable def tailHit (t u : Secret k) (A : A0) : ℝ :=
  if A *ᵥ binaryEmbed t = A *ᵥ binaryEmbed u then 1 else 0

theorem tail_cross (t u : Secret k) (i : Fin N) (ht : t i = true) (hu : u i = false) :
    Qt * expectation ($ᵗ A0) (tailHit k t u) = 1 := by
  have he (A : A0) : (∑ w : Rtail, tailHit k t u (A + maskDelta k i w)) = 1 := by
    have hx (w : Rtail) :
        A *ᵥ binaryEmbed t + w = A *ᵥ binaryEmbed u ↔
        w = A *ᵥ binaryEmbed u - A *ᵥ binaryEmbed t := by rw [add_comm,eq_sub_iff_add_eq]
    simp only [tailHit,add_mulVec,mask_mul,ht,hu,ite_true,Bool.false_eq_true,ite_false,
      add_zero,hx,Finset.sum_ite_eq',Finset.mem_univ]
  calc
    _ = ∑ _w : Rtail, expectation ($ᵗ A0) (tailHit k t u) := by simp
    _ = ∑ w : Rtail, expectation ($ᵗ A0) (fun A ↦ tailHit k t u (A + maskDelta k i w)) :=
      Finset.sum_congr rfl fun w _ ↦ (uniform_add (maskDelta k i w) _).symm
    _ = _ := by
      rw [← Span.sum_E ($ᵗ A0) (fun w A ↦ tailHit k t u (A + maskDelta k i w))]
      simp_rw [he,expectation_const]

theorem tail_probability (t u : Secret k) (hne : t ≠ u) :
    Qt * expectation ($ᵗ A0) (tailHit k t u) = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  cases ht : t i <;> cases hu : u i <;> simp [ht,hu] at hi
  · have h : tailHit k t u = tailHit k u t := by
      funext A
      unfold tailHit
      simp only [eq_comm (a := A *ᵥ binaryEmbed t)]
    rw [h]
    exact tail_cross k u t i hu ht
  exact tail_cross k t u i ht hu

theorem mask_card : Q = (modulus k : ℝ) * Qt := by
  have hd : 1 ≤ size k := by unfold size scale; exact Nat.one_le_pow _ _ (by omega)
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
  exact (congrArg (fun a ↦ (modulus k : ℝ)^a) (Nat.sub_add_cancel hd).symm).trans
    ((pow_succ _ _).trans (mul_comm _ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
