import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixRoundRates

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

local notation "secrets" => ($ᵗ Secret k)
local notation "masks" => ($ᵗ (A₀))

def DyadicHard : Prop :=
  ∀ (P : Polynomial ℕ) (G : ∀ j, RadixGuess j), (∀ j, SmallFits j (G j) (P.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (dyadicWins j (G j)))

def RoundedHard : Prop :=
  ∀ (P : Polynomial ℕ) (G : ∀ j, RadixGuess j), (∀ j, SmallFits j (G j) (P.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (gridWins j (G j)))

theorem dyadic_iff : RadixHard ↔ DyadicHard := by
  constructor
  · intro h P G hg
    refine negligible_of_le ?_ (negligible_ofReal_add (h P G hg)
      GSWOneCircular.native_overhead_negligible)
    intro j
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp
      (abs_sub_le_iff.mp (dyadic_close j (G j))).2)
  intro h P G hg
  refine negligible_of_le ?_ (negligible_ofReal_add (h P G hg)
    GSWOneCircular.native_overhead_negligible)
  intro j
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp
    (abs_sub_le_iff.mp (dyadic_close j (G j))).1)

theorem rounded_iff : DyadicHard ↔ RoundedHard := by
  constructor
  · intro h P G hg
    have he (j : ℕ) : ∃ l : Fin (dimension j), 1 ≤ j →
        gridWins j (G j) ≤ (1/2:ℝ)^j + (dimension j:ℝ)*dyadicWins j (G j ∘ undither j l) := by
      by_cases hj : 1 ≤ j
      · obtain ⟨l,hl⟩ := grid_from_noisy j (G j) hj
        exact ⟨l,fun _ ↦ hl⟩
      exact ⟨⟨0,by have := dim_large j; omega⟩,fun h1 ↦ (hj h1).elim⟩
    choose l hl using he
    have hn := h (roundPoly+P) (fun j ↦ G j ∘ undither j (l j))
      (fun j ↦ prep_fits j _ P (hg j) _ (undither_gates j _))
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      DiscreteGaussianTail.half_pow_negligible (scaled Tangent.Clique.Direct.Flip.Original.size hn))
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    rw [Tangent.Clique.Direct.Flip.Original.size_eq]
    exact ENNReal.ofReal_le_ofReal (hl j hj)
  intro h P G hg
  have he (j : ℕ) : ∃ (l : Fin (dimension j)) (a : Fin (count j) → ZMod (2 * radius j)),
      1 ≤ j → dyadicWins j (G j) ≤ (1/2:ℝ)^j +
        (dimension j:ℝ)*gridWins j (G j ∘ dither j l a) := by
    by_cases hj : 1 ≤ j
    · obtain ⟨l,a,hl⟩ := noisy_from_grid j (G j) hj
      exact ⟨l,a,fun _ ↦ hl⟩
    exact ⟨⟨0,by have := dim_large j; omega⟩,0,fun h1 ↦ (hj h1).elim⟩
  choose l a hl using he
  have hn := h (roundPoly+P) (fun j ↦ G j ∘ dither j (l j) (a j))
    (fun j ↦ prep_fits j _ P (hg j) _ (dither_gates j _ _))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    DiscreteGaussianTail.half_pow_negligible (scaled Tangent.Clique.Direct.Flip.Original.size hn))
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  rw [Tangent.Clique.Direct.Flip.Original.size_eq]
  exact ENNReal.ofReal_le_ofReal (hl j hj)

theorem oneWay_iff_rounded : OneWay ↔ RoundedHard :=
  radix_iff.trans (dyadic_iff.trans rounded_iff)

theorem circular_iff_rounded (hl : Hard dimension) : Circular ↔ RoundedHard :=
  (circular_iff_oneWay hl).trans oneWay_iff_rounded

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
