import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixJoint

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

def sectionLow (Y : LowColumns k) : Columns k := fun i j ↦ ↑(Y i j).val

theorem section_low : Function.RightInverse (sectionLow k) (reduceMatrix k) := by
  intro Y
  funext i j
  change reduceWord k (↑(Y i j).val) = Y i j
  rw [map_natCast,ZMod.natCast_zmod_val]

def completeLow := Lift.adjust (reduceMatrix k) (sectionLow k)

theorem complete_low_eq (Y : LowColumns k) (C : Columns k) :
    reduceMatrix k (completeLow k Y C) = Y :=
  Lift.projects _ _ (section_low k) Y C

def liftedChallenge : ProbComp (Columns k) := do
  let Y ← lowProjected k
  let C ← $ᵗ Columns k
  return completeLow k Y C

def onLow (K : Columns k → ProbComp Bool) (Y : LowColumns k) : ProbComp Bool :=
  ($ᵗ Columns k) >>= fun C ↦ K (completeLow k Y C)

theorem lifted_uniform (K : ∀ j, Columns j → ProbComp Bool) :
    negligible (fun j ↦ ENNReal.ofReal
      ((liftedChallenge j >>= K j).boolDistAdvantage (($ᵗ Columns j) >>= K j))) := by
  refine negligible_of_le ?_ (low_uniform (fun j ↦ onLow j (K j)))
  intro j
  have h := Lift.lift_uniform _ _ (section_low j) (fun _ C ↦ K j C)
  unfold ProbComp.boolDistAdvantage
  rw [← probOutput_congr (rfl : true = true) h]
  unfold onLow
  simp only [liftedChallenge,bind_assoc,pure_bind,completeLow,le_refl]


def fullCandidate (X : SmallBatch) : Solution k := upWord k ∘ lowCandidate k (g X) X

theorem full_solves (H : LowSeed k) (X : SmallBatch) (C : Columns k) :
    Solves k (completeLow k (projectLow k H X) C) (fullCandidate k g X) ↔
    lowAccepts k (g X) X := by
  rw [fullCandidate,solves_up,complete_low_eq,low_solves_iff]

noncomputable def liftedJoint :=
  expectation ($ᵗ LowSeed k) fun H ↦ expectation ($ᵗ Secret k) fun a ↦
    expectation (smallKey k a) fun X ↦ expectation ($ᵗ Columns k) fun C ↦
      if Solves k (completeLow k (projectLow k H X) C) (fullCandidate k g X)
        then (1:ℝ) else 0

theorem lifted_eq : liftedJoint k g = radixJoint k g := by
  simp only [liftedJoint,full_solves,expectation_const,radix_score]

theorem failure_iff_lifted (hl : Hard dimension) :
    ¬Circular ↔ ∃ (P : Polynomial ℕ) (G : ∀ j, RadixGuess j),
      (∀ j, SmallFits j (G j) (P.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (liftedJoint j (G j))) := by
  simp_rw [lifted_eq]
  rw [circular_iff_radix_joint hl]
  push Not
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
