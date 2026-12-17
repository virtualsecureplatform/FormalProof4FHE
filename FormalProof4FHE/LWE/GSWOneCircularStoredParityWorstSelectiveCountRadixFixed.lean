import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixCompile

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

theorem extend_mod_zero (H : HSeed k) (v : Reduced k)
    (hv : ∀ j, reduceWord k (v j) = 0) (i : Fin M) :
    reduceWord k (Lift.extend k H v i) = 0 := by
  unfold Lift.extend
  split
  · simp only [Lift.liftVector,mulVec,dotProduct,map_sub,map_sum,map_mul,hv,
      mul_zero,Finset.sum_const_zero,sub_self]
  exact map_zero _

theorem repair_fixed (C : Columns k) (Y : Batch k)
    (h : reduceMatrix k C = projectLow k (modSeed k (seedOf k C)) (modBatch k Y)) :
    modView k (Worst.finish k C Y) = modBatch k Y := by
  let H := seedOf k C
  let d := ((combine k).symm C).2 - Lift.project k H Y
  have ha (i : Fin N) (j : Fin d₀) : reduceWord k (d.1 i j) = 0 := by
    change reduceWord k (C (.inr (.inl i)) j - compress (index k) H (Y.1 i) j) = 0
    rw [map_sub,mod_compress]
    exact sub_eq_zero.mpr (congrFun (congrFun h (.inr (.inl i))) j)
  have hb (j : Fin d₀) : reduceWord k (d.2 j) = 0 := by
    change reduceWord k (C (.inl ()) j - compress (index k) H Y.2 j) = 0
    rw [map_sub,mod_compress]
    exact sub_eq_zero.mpr (congrFun (congrFun h (.inl ())) j)
  rw [modView,raw,Worst.finish,readView_storeTranscript]
  change modBatch k (Y + Lift.sections k H d) = _
  refine Prod.ext ?_ ?_
  · ext i j
    change reduceWord k (Y.1 i j + Lift.extend k H (d.1 i) j) = reduceWord k (Y.1 i j)
    rw [map_add,extend_mod_zero k H _ (ha i),add_zero]
  funext j
  change reduceWord k (Y.2 j + Lift.extend k H d.2 j) = reduceWord k (Y.2 j)
  rw [map_add,extend_mod_zero k H _ hb,add_zero]

def canonicalDraft (X : SmallBatch) : Batch k :=
  (Matrix.of (fun i j ↦ ↑(X.1 i j).val),fun j ↦ ↑(X.2 j).val)

theorem canonical_mod (X : SmallBatch) : modBatch k (canonicalDraft k X) = X := by
  refine Prod.ext ?_ ?_
  · ext i j
    change reduceWord k (↑(X.1 i j).val) = X.1 i j
    rw [map_natCast,ZMod.natCast_zmod_val]
  funext j
  change reduceWord k (↑(X.2 j).val) = X.2 j
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem exact_draft (H : LowSeed k) (X : SmallBatch) (C : Columns k) :
    draftLow k (fun _ ↦ canonicalDraft k X) (completeLow k (projectLow k H X) C) = X := by
  let U := completeLow k (projectLow k H X) C
  have he : modSeed k (seedOf k U) = H := by
    funext i j
    exact congrFun (congrFun (complete_low_eq k (projectLow k H X) C) (.inr (.inr i))) j
  have hh : reduceMatrix k U = projectLow k (modSeed k (seedOf k U))
      (modBatch k (canonicalDraft k X)) := by
    rw [he,canonical_mod]
    exact complete_low_eq k _ _
  exact (repair_fixed k U _ hh).trans (canonical_mod k X)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
