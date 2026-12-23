import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotExchange

/-! # Uniformity of the exchange for erased rows -/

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

theorem spread_back (f : Depth ↪ Fin D) (x y : Depth → R) :
    spread k f (y-x) = - spread k f (x-y) := by
  funext i
  simp only [spread,Pi.neg_apply,Pi.sub_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split <;> simp

theorem back_first (X : CType) (B : Columns k) :
    injectSIS k T ht (injectSIS k T ht X B) (returnSIS k T ht X B) = X := by
  have hs := (frame_same k T ht _ _ (inject_row k T ht X B)).1
  apply Matrix.ext
  intro i l
  by_cases hi : i ∈ T
  · rw [inject_row k T ht _ _ i hi,inject_row k T ht _ _ i hi]
  have he : injectSIS k T ht (injectSIS k T ht X B) (returnSIS k T ht X B) i =
      injectSIS k T ht X B i + spread k (frame k T ht X).slot
        (projectedRow k T ht X i - B (inr (inl i))) := by
    change (if i ∈ T then _ else _ + spread k _ _) = _
    rw [ite_eq_right hi,hs,inject_projection,ite_eq_right hi]
    simp [returnSIS,hi]
  rw [he,spread_back]
  change ((if i ∈ T then X i else X i + spread k _ _) + -_) l = _
  rw [ite_eq_right hi,add_neg_cancel_right]

theorem back_second (X : CType) (B : Columns k) :
    returnSIS k T ht (injectSIS k T ht X B) (returnSIS k T ht X B) = B := by
  funext i
  rcases i with _|i|i
  · rfl
  · by_cases hi : i ∈ T <;> simp [returnSIS,hi,inject_projection]
  rfl

noncomputable def swapSIS : Equiv.Perm (CType × Columns k) :=
  let g := fun p : CType × Columns k ↦
    (injectSIS k T ht p.1 p.2, returnSIS k T ht p.1 p.2)
  have hi : Function.Involutive g := by
    rintro ⟨X,B⟩
    exact Prod.ext (back_first k T ht X B) (back_second k T ht X B)
  ⟨g,g,hi,hi⟩

theorem erased_mean (J : CType → ℝ) :
    (𝔼 X, J X) = 𝔼 X, 𝔼 B, J (injectSIS k T ht X B) := by
  have h := Fintype.expect_equiv (swapSIS k T ht) (fun p ↦ J (injectSIS k T ht p.1 p.2))
    (fun p ↦ J p.1) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at h
  simpa using h.symm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
