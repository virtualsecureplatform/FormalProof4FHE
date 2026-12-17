import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixHash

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

theorem low_finite (K : LowColumns k → ProbComp Bool) :
    (lowProjected k >>= K).boolDistAdvantage (($ᵗ LowColumns k) >>= K) ≤
      Real.sqrt ((D:ℝ)^d₀ / 2^N) / 2 + Real.sqrt ((D:ℝ)^d₀ / 2^r) := by
  let bad := fun H : LowSeed k ↦ ¬ Tensor.Difference.coversAll H
  have hb : Pr[bad | $ᵗ LowSeed k].toReal ≤ Real.sqrt ((D:ℝ)^d₀ / 2^r) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow] using
      Tensor.Difference.failure bad (fun _ h hn ↦ hn h)
  unfold ProbComp.boolDistAdvantage
  rw [← probOutput_congr (rfl : true = true) (random_low k K)]
  simp only [lowProjected,bind_assoc,pure_bind]
  refine le_trans (average_bound _ _ _ bad (by positivity :
    0 ≤ Real.sqrt ((D:ℝ)^d₀ / 2^N) / 2) ?_) (add_le_add le_rfl hb)
  intro H h
  exact low_conditional k K H (not_not.mp h)

theorem low_uniform (K : ∀ j, LowColumns j → ProbComp Bool) :
    negligible (fun j ↦ ENNReal.ofReal
      ((lowProjected j >>= K j).boolDistAdvantage (($ᵗ LowColumns j) >>= K j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  have hd : radixSize j ≤ modulus j := by
    rw [← radix_factor]
    exact Nat.le_mul_of_pos_left _ (chunk_pos j)
  have he (n : ℕ) (h : scale j ^ 2 * depth j + 2*j ≤ n) :
      Real.sqrt ((radixSize j:ℝ)^depth j / 2^n) ≤ (1/2:ℝ)^j := by
    refine le_trans ?_ (exponential j n h)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hd) _) (by positivity))
  apply ENNReal.ofReal_le_ofReal
  exact (low_finite j (K j)).trans (add_le_add
    ((div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans (he _ (entropy j hj).1))
    (he _ (entropy j hj).2))

theorem low_matrix_secure (hs : UniformSIS) (P : Polynomial ℕ) (F : ∀ j, LowSolver j)
    (hf : ∀ j, LowFits j (F j) (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      Pr[= true | lowProjected j >>= lowCheck j (F j)].toReal) := by
  refine negligible_of_le ?_ (negligible_ofReal_add (low_uniform (fun j ↦ lowCheck j (F j)))
    (low_sis_secure hs P F hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold ProbComp.boolDistAdvantage
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
