import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixEndpoint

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


theorem down_sample_gap (P : (b₀) → Prop) :
    |(expectation E fun e ↦ if P (downWord k ∘ e) then (1:ℝ) else 0) -
      (expectation idealNoise fun e ↦ if P (downWord k ∘ e) then (1:ℝ) else 0)| ≤
      (M:ℝ)*(1/2:ℝ)^retries k := by
  have ht : tvDist E idealNoise ≤ (M:ℝ)*(1/2:ℝ)^retries k := by
    unfold ProbComp.sampleIID
    refine (FiniteProduct.tvDist_fin_mOfFn_le_sum _ _ _).trans ?_
    simpa [fresh] using Finset.sum_le_sum (s := Finset.univ (α := Fin M))
      (fun _ _ ↦ UniformInterval.sample_tvDist_le (modulus k) wide (retries k))
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_map_le (fun e ↦ decide (P (downWord k ∘ e))) _ _).trans ht)
  simpa only [← RandomCheck.indicator,expectation_map,decide_eq_true_eq] using! h

theorem down_noise_gap (P : (b₀) → Prop) :
    |(expectation E fun e ↦ if P (downWord k ∘ e) then (1:ℝ) else 0) -
      (expectation ($ᵗ U) fun a ↦ if P (dyadicError k a) then (1:ℝ) else 0)| ≤ cost₀ := by
  have he := dyadic_gap k P
  rw [abs_sub_comm] at he
  refine (abs_sub_le _ _ _).trans ((add_le_add (down_sample_gap k P) he).trans ?_)
  rw [GSWOneCircular.overhead,Reduction.loss,← mul_add,add_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (chunk_pos k).trans_le (Nat.le_add_left W (narrowPrecision k))
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

def phaseLow (A : A₀) := binaryEmbed s ᵥ* A + reducedSignal k s

def dyadicKey : ProbComp (SmallBatch) := do
  let A ← $ᵗ (A₀)
  let a ← $ᵗ U
  return (A,phaseLow k s A + dyadicError k a)

theorem dyadic_distance (P : (SmallBatch) → Prop) :
    |(expectation (smallKey k s) fun X ↦ if P X then (1:ℝ) else 0) -
      (expectation (dyadicKey k s) fun X ↦ if P X then (1:ℝ) else 0)| ≤ cost₀ := by
  simp only [smallKey,dyadicKey,Span.bind_E,expectation_pure]
  refine (abs_average _ _ _).trans ?_
  conv_rhs => rw [← expectation_const ($ᵗ (A₀)) cost₀]
  apply Span.mono_E
  intro A
  exact down_noise_gap k (fun e ↦ P (A,phaseLow k s A + e))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
