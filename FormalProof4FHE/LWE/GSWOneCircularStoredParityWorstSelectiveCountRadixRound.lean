import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixDither

/-! # Dyadic noise for the reduced key -/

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

theorem dither_law (hk : 1 ≤ k) (hi : s i = true) (P : (SmallBatch) → ℝ) :
    (expectation ($ᵗ U) fun a ↦ expectation ($ᵗ (A₀)) fun A ↦
      P (dither k i a (roundedKey k s A))) = expectation (dyadicKey k s) P := by
  let G := fun (a : U) (A : A₀) ↦
    P (A,phaseLow k s A + dyadicError k (offsetIndex k (phaseLow k s A) + a))
  have he (a : U) :
      (expectation ($ᵗ (A₀)) fun A ↦ P (dither k i a (roundedKey k s A))) =
      expectation ($ᵗ (A₀)) (G a) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    refine congrArg (fun x : ℝ ↦ x / _) ?_
    exact Fintype.sum_equiv (Equiv.addRight (Sketch.patch i (liftBody k a))) _ _
      fun A ↦ congrArg P (dither_eq k s i a hk hi A)
  simp_rw [he]
  unfold G
  rw [swap ($ᵗ U)]
  simp only [dyadicKey,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext A
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  exact Fintype.sum_equiv (Equiv.addLeft (offsetIndex k (phaseLow k s A))) _ _ fun _ ↦ rfl

theorem undither_law (hk : 1 ≤ k) (hi : s i = true) (P : (SmallBatch) → ℝ) :
    (expectation (dyadicKey k s) fun X ↦ P (undither k i X)) =
    expectation ($ᵗ (A₀)) (fun A ↦ P (roundedKey k s A)) := by
  rw [← dither_law k s i hk hi]
  simp only [undither_eq k s i _ hk,expectation_const]

theorem exact_grid (b : b₀) (j : Fin M) :
    (LatticeCrypto.centeredRepr (gridBody k b j - b j)).natAbs ≤ Rad := by
  let a := offsetIndex k b j
  have ha : a.val < 2 * Rad := a.val_lt
  have he : gridBody k b j - b j = (((a.val : ℤ) - Rad : ℤ) : S) := by
    simp [gridBody,dyadicError,a]
  rw [he]
  exact (centeredRepr_intCast_natAbs_le _).trans (by omega)

theorem grid_correct (A : A₀) : lowAccepts k s (roundedKey k s A) := by
  intro j
  have h := exact_grid k (phaseLow k s A) (index k j)
  have he : phaseLow k s A (index k j) = (binaryEmbed s ᵥ* A) (index k j) := by
    rw [phaseLow,Pi.add_apply,public_low_zero,add_zero]
  rw [he] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
