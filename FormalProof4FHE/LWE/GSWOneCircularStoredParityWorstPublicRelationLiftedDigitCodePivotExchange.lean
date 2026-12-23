import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotFrame

/-! # Exchanging projected coordinates with an independent SIS instance -/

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

def spread (f : Depth ↪ Fin D) (b : Depth → R) : Fin D → R :=
  fun l ↦ ∑ m, if f m = l then b m else 0

theorem spread_dot (X : CType) (b : Depth → R) (l : Depth) :
    spread k (frame k T ht X).slot b ⬝ᵥ (frame k T ht X).axis l = b l := by
  simp only [spread,dotProduct,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,ReductionFrame.minor,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']

noncomputable def projectedRow (X : CType) (i : Fin N) : Depth → R :=
  fun l ↦ X i ⬝ᵥ (frame k T ht X).axis l

noncomputable def injectSIS (X : CType) (B : Columns k) : CType :=
  Matrix.of fun i ↦ if i ∈ T then X i else X i +
    spread k (frame k T ht X).slot (B (inr (inl i)) - projectedRow k T ht X i)

noncomputable def returnSIS (X : CType) (B : Columns k) : Columns k :=
  Sum.elim (fun a ↦ B (inl a)) (Sum.elim
    (fun i ↦ if i ∈ T then B (inr (inl i)) else projectedRow k T ht X i)
    (fun a ↦ B (inr (inr a))))

theorem inject_row (X : CType) (B : Columns k) (i : Fin N) (hi : i ∈ T) :
    injectSIS k T ht X B i = X i := by
  funext l
  simp [injectSIS,hi]

theorem inject_projection (X : CType) (B : Columns k) (i : Fin N) :
    projectedRow k T ht (injectSIS k T ht X B) i =
      if i ∈ T then 0 else B (inr (inl i)) := by
  funext l
  rw [projectedRow,(frame_same k T ht _ _ (inject_row k T ht X B)).2]
  by_cases hi : i ∈ T
  · rw [inject_row k T ht X B i hi,ite_eq_left hi]
    exact (frame k T ht X).zero l ⟨i,hi⟩
  rw [ite_eq_right hi]
  change (if i ∈ T then X i else X i + spread k _ _) ⬝ᵥ _ = _
  rw [ite_eq_right hi,add_dotProduct,spread_dot,Pi.sub_apply,projectedRow]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
