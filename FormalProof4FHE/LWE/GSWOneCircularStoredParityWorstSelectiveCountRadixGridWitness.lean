import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixRoundGame

/-! # SIS witnesses independent of the random rounding offset -/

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

local notation "J" => (2 * radius k)
local notation "Z" => ZMod (2 * radius k)
local notation "U" => (Fin M → Z)
local notation "V" => (Fin M → Fin W)
local notation "wide" => wideRadius k
local notation "idealNoise" => ProbComp.sampleIID M (UniformInterval.draw (modulus k) wide)
local notation "cost₀" => GSWOneCircular.overhead M k

attribute [local instance] unit_modulus
open Correction.Affine.Rigidity.Public (swap)


variable (i : Fin (dimension k)) (z : Fin (count k) → ZMod (2 * radius k))

local notation "secrets" => ($ᵗ Secret k)
local notation "masks" => ($ᵗ (A₀))


noncomputable def hideGrid (X : SmallBatch) : SmallBatch :=
  if h : ∃ j, s j = true then dither k h.choose z X else X

theorem offset_invariant (X : SmallBatch) :
    lowCandidate k s (hideGrid k s z X) = lowCandidate k s X := by
  unfold hideGrid
  split
  · next h =>
      have he := phase_patch k s h.choose z h.choose_spec X.1
      unfold phaseLow at he
      rw [add_right_comm] at he
      have ha := add_right_cancel he
      simp only [lowCandidate,lowResidual,dither,ha,add_sub_add_right_eq_sub]
  rfl

def gridMatrix (H : LowSeed k) (X : SmallBatch) (C : Columns k) :=
  completeLow k (projectLow k H X) C

theorem grid_witness (A : A₀) (H : LowSeed k) (C : Columns k)
    (hg : g (roundedKey k s A) = s) :
    Solves k (gridMatrix k H (hideGrid k s z (roundedKey k s A)) C)
      (fullCandidate k g (roundedKey k s A)) := by
  rw [gridMatrix,fullCandidate,hg,← offset_invariant k s z,solves_up,complete_low_eq,
    low_solves_iff]
  have he := congrArg (fun v : LowSolution k ↦ fun j ↦ v (.inr (.inr j)))
    (offset_invariant k s z (roundedKey k s A))
  change lowResidual k s _ = lowResidual k s _ at he
  rw [lowAccepts,he]
  exact grid_correct k s A

theorem grid_necessary (X : SmallBatch) (C : Columns k)
    (h : Solves k C (fullCandidate k g X)) : lowAccepts k (g X) X := by
  rw [fullCandidate,solves_up] at h
  exact fun j ↦ h.2.1 (.inr (.inr j))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
