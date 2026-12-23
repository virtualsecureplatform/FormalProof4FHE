import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixPlant

/-! # Compiling recovery on a genuine batch with embedded public masks -/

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
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim
open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public (swap)
open GSWMixedStoredView TFHE.NoiseBounds
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

variable (f : Guess k) (s : Secret k) (A : Table k) (b : Body k) (W : Columns k)
variable (P : Polynomial ℕ)

open Correction.Affine.Rigidity.Public.Rows (witness)
local notation "w" => width k

theorem zero_pair (t : Secret k) :
    pairVector k s 0 t = pad k (delta k s t) := by
  funext i
  rcases i with _|i|j <;>
    simp [pairVector,Pi.sub_apply,candidate,witness,pad,delta,
      Affine.Rigidity.Public.Rows.Projection.residual,raw,readView_storeTranscript]

def plantBatch := (plant k A W,actual k s (plant k A W) b)

theorem plant_batch_gates :
    BatchSize (matrixWires k) w (plantBatch k s A b) (feedCost N D w) := by
  have hq : modulus k = 2^w := by unfold modulus; rfl
  have hm (i j) : Has (matrixWires k) w (fun X ↦ plant k A X i j) 0 := by
    by_cases hj : j.val < depth k
    · simp only [plant,Matrix.of_apply,dite_eq_left hj]
      exact Worst.entry k _ _
    simp only [plant,Matrix.of_apply,dite_eq_right hj]
    exact constant _
  constructor
  · intro i j
    exact (hm i j).budget (Nat.zero_le _)
  intro j
  have hv := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ times hq (hm i j) (binaryEmbed s i)) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hv
  simp only [plantBatch,actual,Pi.add_apply,add_assoc]
  refine (plus hq hv (constant _)).budget ?_
  unfold feedCost
  dsimp only
  refine le_trans ?_ (Nat.le_add_left _ _)
  unfold scaleCost
  gcongr
  omega

theorem plant_gates (hf : Fits k f (P.eval k)) :
    finderFits k (onPlant k f s A b) ((feedPoly+P).eval k) := by
  have hp : feedPoly.eval k = (N+1)*M*w*feedCost N D w := by
    simp only [feedPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
      Tangent.Clique.Direct.Flip.Original.size_eq,rowPolynomial_eval]
    rfl
  have hg : Builds (matrixWires k) (pull (fun C ↦ save (plantBatch k s A b C))
      (StoredParity.Circuit.wires k)) (feedPoly.eval k) := by
    unfold StoredParity.Circuit.wires stored pull
    rw [Set.image_image,hp]
    simp only [Function.comp_def,readView_storeTranscript]
    exact bundle (plant_batch_gates k s A b)
  intro i
  have ht := (hf i).subst (fun C ↦ save (plantBatch k s A b C))
  unfold pull at ht
  rw [Set.image_singleton] at ht
  rw [Polynomial.eval_add]
  exact hg.series ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
