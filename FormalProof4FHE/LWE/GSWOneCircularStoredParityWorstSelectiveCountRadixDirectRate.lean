import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixDirectGates

/-! # Binary witnesses on a block of public masks -/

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


local notation "blocks" => ($ᵗ (B₀))
variable (A : Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (radixSize k)))
  (B : Matrix (Fin (dimension k)) (Fin (depth k)) (ZMod (radixSize k)))


variable (v : Fin (count k) → ZMod (radixSize k))


noncomputable def directRate :=
  Pr[= true | directDraw k >>= lowCheck k (directSolver k g z A v)].toReal

theorem direct_bound (hk : 3 ≤ k) :
    directRate k g z A v ≤
      Pr[= true | ($ᵗ LowColumns k) >>= lowCheck k (directSolver k g z A v)].toReal +
        (1/2:ℝ)^k := by
  have hd : D ≤ modulus k := by
    rw [← radix_factor]
    exact Nat.le_mul_of_pos_left _ (chunk_pos k)
  have he := exponential k N (entropy k hk).1
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans ((direct_distance k _).trans ?_)
  refine (div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans (le_trans ?_ he)
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hd) _) (by positivity))

noncomputable def suppliedRate (labels : Secret k → (b₀)) :=
  expectation secrets fun t ↦ expectation blocks fun Y ↦
    recovers k t g (supply k z A (labels t) (directMatrix k t Y 0))

theorem supplied_le : suppliedRate k g z A (fun _ ↦ v) ≤ directRate k g z A v := by
  rw [directRate,PartialSearch.event]
  simp only [directDraw,Span.bind_E,expectation_pure,lowCheck,← RandomCheck.indicator,
    decide_eq_true_eq]
  rw [← expectation_const ($ᵗ LowSeed k) (suppliedRate k g z A _)]
  apply Span.mono_E
  intro H
  unfold suppliedRate
  rw [swap secrets]
  apply Span.mono_E
  intro Y
  apply Span.mono_E
  intro t
  unfold recovers
  split
  · next h =>
      have he : directSolver k g z A v (directMatrix k t Y H) = directVector k t :=
        congrArg (directVector k) h
      rw [he,ite_eq_left (direct_solves k t Y H)]
  split <;> norm_num


theorem supplied_exact (hk : 3 ≤ k) :
    (expectation masks fun X ↦ expectation ($ᵗ U) fun b ↦
      suppliedRate k g b X (fun t ↦ phaseLow k t X)) = dyadicWins k g := by
  simp only [suppliedRate,supply_true k _ _ _ _ hk,dyadicWins,dyadicRate,dyadicKey,
    Span.bind_E,expectation_pure]
  rw [swap masks]
  have he (t : Secret k) := swap masks ($ᵗ U) (fun Y b ↦ recovers k t g (Y,phaseLow k t Y + dyadicError k b))
  simp_rw [he]
  rw [swap secrets]
  apply congrArg (expectation ($ᵗ U))
  funext b
  rw [swap masks]
  apply congrArg (expectation secrets)
  funext t
  exact exchange_average k hk (fun Y ↦ recovers k t g (Y,phaseLow k t Y + dyadicError k b))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
