import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixNearGates

/-! # Efficient extraction from two approximate syndrome witnesses -/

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
variable (U : Columns k → Secret k)


noncomputable def twoCost (p : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let a := w*(4*w+2)
  finderCost p + (finderCost p + w*(2*a)) + a

theorem two_gates (ht : finderFits k T (P.eval k)) (hu : finderFits k U (P.eval k))
    (i : Coords k) :
    Has (matrixWires k) (width k) (fun V ↦ pairVector k (U V) A (T V) i)
      ((twoCost P).eval k) := by
  have hq : modulus k = 2^(width k) := by unfold modulus; rfl
  simp only [twoCost,pairVector,Pi.sub_apply,sub_eq_add_neg,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_ofNat]
  exact plus hq (fixed_candidate_gates k A T P ht i)
    (negate hq (fixed_candidate_gates k A U P hu i))

def nearHit (t : Secret k) : Prop :=
  t ≠ s ∧ Short k (pairVector k s A t) ∧
    ∀ i, Dual.mag ((asMatrix k W *ᵥ pairVector k s A t) i) ≤ Approx.tolerance k

theorem nearHit_iff (t : Secret k) :
    nearHit k s A W t ↔ Approx.near k W (pairVector k s A t) := by
  have hn : pairVector k s A t ≠ 0 ↔ t ≠ s := by
    have hz : pairVector k s A s = 0 := by rw [pairVector,sub_self]
    rw [← hz,(pair_injective k s A).ne_iff]
  unfold nearHit Approx.near
  rw [hn]

noncomputable def twoRate :=
  expectation ($ᵗ Columns k) fun V ↦ if nearHit k (U V) A V (T V) then (1:ℝ) else 0

theorem two_secure (hl : Hard depth) (X : ∀ j, Table j)
    (F G : ∀ j, Columns j → Secret j)
    (hf : ∀ j, finderFits j (F j) (P.eval j))
    (hg : ∀ j, finderFits j (G j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (twoRate j (X j) (F j) (G j))) := by
  have ht := Approx.secure hl (twoCost P)
    (fun j V ↦ pairVector j (G j V) (X j) (F j V))
    (fun j ↦ two_gates j (X j) (F j) P (G j) (hf j) (hg j))
  unfold twoRate
  simp_rw [nearHit_iff]
  exact ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
