import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixMixture

/-! # Exact strength of the short-block compression condition -/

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



theorem short_secure (G : ∀ j, RadixGuess j) (E₁ : ∀ j, Encoder j)
    (he : ∀ᶠ j in Filter.atTop, narrow j (E₁ j)) :
    negligible (fun j ↦ ENNReal.ofReal (codedWins j (G j) (E₁ j))) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [he] with j hj
  exact ENNReal.ofReal_le_ofReal ((short_unconditional j _ _ hj).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))

theorem empty_code (hk : 3 ≤ k) : narrow k (fun _ _ _ ↦ 0) := by
  intro X b
  have h : 0 + (reserve k + k) ≤ N := by
    rw [reserve_size k (by omega),zero_add]
    have hn : N = 2 * scale k ^ 5 := by
      simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
    have hm : 1 + (k - 3) + 3 = scale k := by unfold scale; omega
    rw [hn,← hm]
    have ha : k = (k-3)+3 := by omega
    generalize k - 3 = x at ha ⊢
    rw [ha]
    ring_nf
    omega
  exact encodable_bits k h (fun _ _ ↦ false) (fun _ ↦ 0)

theorem compression_iff_oneWay : LabelCompression ↔ OneWay := by
  rw [radix_iff,dyadic_iff]
  constructor
  · intro hc P G hg
    obtain ⟨Q,R₁,G₁,F₁,δ,_,hn,hd,hb⟩ := hc P G hg
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (scaled R₁ (short_secure G₁ F₁ hn)) hd)
    filter_upwards [hb,Filter.eventually_ge_atTop 3] with j hj hj'
    rw [authentic_eq j _ hj'] at hj
    exact ENNReal.ofReal_le_ofReal hj
  intro h P G hg
  refine ⟨P,0,G,(fun _ _ _ _ ↦ 0),(fun j ↦ dyadicWins j (G j)),hg,?_,h P G hg,?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    exact empty_code j hj
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  rw [authentic_eq j _ hj]
  simp

theorem circular_iff_compression (hl : Hard dimension) :
    Circular ↔ LabelCompression :=
  (circular_iff_oneWay hl).trans compression_iff_oneWay.symm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
