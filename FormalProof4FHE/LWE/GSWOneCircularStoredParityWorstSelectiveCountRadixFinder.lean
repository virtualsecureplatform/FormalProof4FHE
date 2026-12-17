import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixSyndromeGame

/-! # Circuits for a second secret with a matching syndrome -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

variable (G : Response k)

variable (s : Secret k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)

variable {l : ℕ} (tag : Secret k → Fin l → Bool) (m : ℕ)
variable (A : Table k) (b : Record k → Body k)

open Correction.Affine.Rigidity.Public.Rows (witness index)
open Correction.Affine.Rigidity.Public.Rows.Projection
open TFHE.NoiseBounds
variable (H : Matrix (Fin (size k)) (Fin (count k)) (ZMod (modulus k))) (E : Table k)
local notation "Y₀" => (embedRows k C * H + E)

variable (J : HSeed k) (y : Body k)


variable (W : Columns k)

open IntervalCover.Circuit.Gates.Elimination
open Correction.Affine.Rigidity.Public.Rows (Coords)
open LeftoverHash
variable (T : Columns k → Secret k) (P : Polynomial ℕ)

def finderFits (a : ℕ) := ∀ i, Builds (matrixWires k) {fun U ↦ T U i} a

noncomputable def finderCost (p : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  w*(p+0+1) + ((Tangent.Clique.Direct.Flip.Original.size*(w*(p+0+1)+u)+v) + u)

set_option maxHeartbeats 1000000 in
theorem fixed_candidate_gates (ht : finderFits k T (P.eval k)) (i : Coords k) :
    Has (matrixWires k) (width k) (fun U ↦ candidate k (save (A,0)) (T U) i)
      ((finderCost P).eval k) := by
  let w := width k
  let a := P.eval k
  have he : (finderCost P).eval k =
      w*(a+0+1) + ((N*(w*(a+0+1)+adder w)+scaleCost w) + adder w) := by
    simp only [a,finderCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,
      Tangent.Clique.Direct.Flip.Original.size_eq]
    rfl
  rw [he]
  rcases i with _|i|j
  · exact (constant (-1 : R)).budget (Nat.zero_le _)
  · change Has _ _ (fun U ↦ if T U i then (1:R) else 0) _
    exact (IntervalCover.Circuit.Gates.Validation.select (w := w) (ht i)
      (constant (1:R))).budget (Nat.le_add_right _ _)
  have hq : modulus k = 2^w := by unfold modulus; rfl
  have hv (l : Fin N) : Has (matrixWires k) w (fun U ↦
      binaryEmbed (T U) l * A l (index k j)) (w*(a+0+1)) := by
    simp only [binaryEmbed,ite_mul,one_mul,zero_mul]
    exact IntervalCover.Circuit.Gates.Validation.select (ht l) (constant _)
  have hx := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _ hv Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hx
  simp only [candidate,witness,Sum.elim_inr,Affine.Rigidity.Public.Rows.Projection.residual,
    raw,readView_storeTranscript,Function.comp_apply,sub_eq_add_neg]
  exact (plus hq (constant (0:R)) (negate hq hx)).budget (by omega)

theorem finder_gates (ht : finderFits k T (P.eval k)) (i : Coords k) :
    Has (matrixWires k) (width k) (fun U ↦ pairVector k s A (T U) i)
      ((finderCost P + (Polynomial.X+1)^2*(4*(Polynomial.X+1)^2+2)).eval k) := by
  have hq : modulus k = 2^(width k) := by unfold modulus; rfl
  simp only [pairVector,Pi.sub_apply,sub_eq_add_neg,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_ofNat]
  exact plus hq (fixed_candidate_gates k A T P ht i)
    (constant (-candidate k (save (A,0)) s i))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
