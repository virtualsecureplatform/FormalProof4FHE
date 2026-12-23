import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeHiddenUniform

/-! # Compiling row planting and the original matrix decoder -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination

def plantCost (n w : ℕ) := 0 + (n*(0+scaleCost w+adder w)+scaleCost w) + adder w

theorem plant_entry (j : Fin N) (t : Secret k) (i : Fin N) (l : Fin D) :
    Has (codeWires k) W (fun C ↦ plantRow k j t C i l) (plantCost N W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hc (a : Fin N) : Has (codeWires k) W (fun C ↦ C a l) 0 := by
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨((a,l),u),rfl⟩
  have hu := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun a ↦ times hq (hc a) (binaryEmbed t a)) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hu
  by_cases hi : i = j
  · simp only [plantRow,restoreRow,Matrix.sub_apply,adjust,of_apply,hi,ite_true,blank,
      Bool.false_eq_true,ite_false,Pi.neg_apply,neg_neg,sub_eq_add_neg]
    exact plus hq (hc j) (negate hq hu)
  simp only [plantRow,restoreRow,Matrix.sub_apply,adjust,of_apply,hi,ite_false,sub_zero]
  exact (hc i).budget (Nat.zero_le _)

noncomputable def plantPoly : Polynomial ℕ :=
  let n := Tangent.Clique.Direct.Flip.Original.size
  let d := (Polynomial.X+1)^3
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  n*d*w*(0+(n*(0+v+u)+v)+u)

theorem plant_bundle (j : Fin N) (t : Secret k) :
    Builds (codeWires k) (pull (plantRow k j t) (codeWires k)) (plantPoly.eval k) := by
  have h := collect (fun z : Fin N × Fin D ↦ plant_entry k j t z.1 z.2)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  refine (h.series (Builds.wires ?_)).budget ?_
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact Or.inr ⟨z,rfl⟩
  simp only [plantPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
    Tangent.Clique.Direct.Flip.Original.size_eq,add_zero]
  exact le_rfl

theorem trial_finder (p : Plan k) (j : Fin N) (t : Secret k) (g : MatrixReader k)
    (H : HType) (E : AType) (e : Body k) (B : Polynomial ℕ) (hg : Reads k g (B.eval k)) :
    SmallFinder k (fun C ↦ g (matrixInput k p j C t H E e)) ((feedPoly+B).eval k) := by
  have hp : feedPoly.eval k = (N+1)*M*W*feedCost N D W := by
    simp only [feedPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
      Tangent.Clique.Direct.Flip.Original.size_eq,rowPolynomial_eval]
    rfl
  let F := fun C ↦ matrixInput k p j C t H E e
  have hw : Builds (codeWires k) (pull F (pull (bare k) (StoredParity.Circuit.wires k)))
      (feedPoly.eval k) := by
    unfold StoredParity.Circuit.wires stored pull bare
    rw [Set.image_image,Set.image_image,hp]
    simp only [Function.comp_def,readView_storeTranscript]
    apply bundle
    constructor
    · intro i l
      have h := (feed_gates k allCols id (fun _ ↦ rowTape k j e) (fun _ ↦ 0)
        H (E + delta k p t) 0 0 t).mask i l
      simpa only [F,matrixInput,feed,fill,Disclosure.Selective.mix,Matrix.of_apply,ite_true,id_eq,
        add_assoc] using h
    intro l
    exact (constant _).budget (Nat.zero_le _)
  intro i
  have h := (hg i).subst F
  unfold pull at h
  rw [Set.image_singleton] at h
  rw [Polynomial.eval_add]
  exact hw.series h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
