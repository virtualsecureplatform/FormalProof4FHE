import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixLift

/-! # Reducing the modulus of the full fresh batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)

variable (F : Columns k → Batch k)

def modBatch (X : Batch k) : SmallBatch :=
  (Matrix.of (fun i j ↦ reduceWord k (X.1 i j)),reduceWord k ∘ X.2)

def modSeed (H : HSeed k) : LowSeed k := fun i j ↦ reduceWord k (H i j)

def modView (v : View k) := modBatch k (raw k v)

def draftLow (C : Columns k) := modView k (Worst.finish k C (F C))

theorem mod_compress (H : HSeed k) (a : Body k) (j : Fin d₀) :
    reduceWord k (compress (index k) H a j) =
      compress (index k) (modSeed k H) (reduceWord k ∘ a) j := by
  simp only [compress,AddMonoidHom.coe_mk,ZeroHom.coe_mk,vecMul,dotProduct,map_sum,
    map_mul,modSeed,Matrix.of_apply,Function.comp_apply]

theorem mod_project (H : HSeed k) (v : View k) :
    reduceMatrix k (matrix k H v) = projectLow k (modSeed k H) (modView k v) := by
  funext i j
  rcases i with _|a|c
  · exact mod_compress k H (raw k v).2 j
  · exact mod_compress k H ((raw k v).1 a) j
  rfl

theorem draft_consistent (C : Columns k) (h : ¬badSeed k C) :
    projectLow k (modSeed k (seedOf k C)) (draftLow k F C) = reduceMatrix k C := by
  rw [draftLow,← mod_project,Worst.finish_eq k C (F C) (not_not.mp h)]

theorem mod_outside (C : Columns k) (i : Fin M) (hi : r ≤ i.val) :
    (draftLow k F C).2 i = (modBatch k (F C)).2 i ∧
    ∀ j, (draftLow k F C).1 j i = (modBatch k (F C)).1 j i :=
  ⟨congrArg (reduceWord k) (Worst.outside k C (F C) i hi).1,
    fun j ↦ congrArg (reduceWord k) ((Worst.outside k C (F C) i hi).2 j)⟩

theorem mod_candidate (v : View k) :
    reduceWord k ∘ candidate k v s = lowCandidate k s (modView k v) := by
  funext i
  rcases i with _|a|c
  · change reduceWord k (-1) = -1
    rw [map_neg,map_one]
  · change reduceWord k (binaryEmbed s a) = binaryEmbed s a
    simp only [binaryEmbed]
    split <;> simp
  simp only [candidate,Correction.Affine.Rigidity.Public.Rows.witness,lowCandidate,
    Sum.elim_inr,Function.comp_apply,Correction.Affine.Rigidity.Public.Rows.Projection.residual,
    lowResidual,Pi.sub_apply,map_sub,
    modView,modBatch,vecMul,dotProduct,map_sum,map_mul,Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [binaryEmbed]
  split <;> simp

def repairedSolver (C : Columns k) :=
  fullCandidate k g (draftLow k F C)

theorem repair_solves (C : Columns k) (h : ¬badSeed k C) :
    Solves k C (repairedSolver k g F C) ↔
    lowAccepts k (g (draftLow k F C)) (draftLow k F C) := by
  rw [repairedSolver,fullCandidate,solves_up,← draft_consistent k F C h,low_solves_iff]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
