import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePivotExchangeLaw

/-! # Circuit cost of exchanging the projected coordinates -/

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

theorem inject_cost (X : CType) (i : Fin N) (j : Fin D) :
    Has (matrixWires k) W (fun B ↦ injectSIS k T ht X B i j) (adder W) := by
  by_cases hi : i ∈ T
  · simp_rw [inject_row k T ht X _ i hi]
    exact (constant _).budget (Nat.zero_le _)
  simp only [injectSIS,Matrix.of_apply,ite_eq_right hi,Pi.add_apply,spread,Pi.sub_apply]
  let f := (frame k T ht X).slot
  by_cases hj : ∃ l, f l = j
  · obtain ⟨l,rfl⟩ := hj
    have he (m) : (frame k T ht X).slot m = f l ↔ m = l := f.injective.eq_iff
    simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have h (B : Columns k) :
        X i (f l) + (B (inr (inl i)) l - projectedRow k T ht X i l) =
          B (inr (inl i)) l + (X i (f l) - projectedRow k T ht X i l) := by abel
    simp_rw [h]
    have hq : modulus k = 2^W := by unfold modulus; rfl
    exact (plus hq (Worst.entry k (inr (inl i)) l)
      (constant (X i (f l) - projectedRow k T ht X i l))).budget (by omega)
  have he (m) : (frame k T ht X).slot m ≠ j := fun h ↦ hj ⟨m,h⟩
  simp only [ite_eq_right (he _),Finset.sum_const_zero,add_zero]
  exact (constant _).budget (Nat.zero_le _)

noncomputable def exchangeCost : Polynomial ℕ :=
  let w := (Polynomial.X+1)^2
  2*(Polynomial.X+1)^5 * (Polynomial.X+1)^3 * w * (w*(4*w+2))

theorem exchange_gates (X : CType) :
    Builds (matrixWires k) (pull (injectSIS k T ht X) (codeWires k)) (exchangeCost.eval k) := by
  have he : exchangeCost.eval k = N * D * W * adder W := by
    simp [exchangeCost,dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,scale,size,adder,width]
  rw [he]
  have hc := collect (fun t : Fin N × Fin D ↦ inject_cost k T ht X t.1 t.2)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  refine (hc.series (Builds.wires ?_)).budget (Nat.le_refl _)
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  exact Or.inr ⟨t,rfl⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
