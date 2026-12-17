import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixCode

/-! # Bounding recovery with secret-dependent replacements -/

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


abbrev Encoder (j : ℕ) :=
  Matrix (Fin (dimension j)) (Fin (count j)) (ZMod (radixSize j)) →
    (Fin (count j) → ZMod (2 * radius j)) → Secret j →
      Fin (count j) → ZMod (radixSize j)

variable (F : Encoder k)
def narrow : Prop := ∀ X b, encodable k (F X b)

noncomputable def codedWins :=
  expectation masks fun X ↦ expectation ($ᵗ U) fun b ↦ suppliedRate k g b X (F X b)


theorem coded_finite (hf : narrow k F) :
    codedWins k g F ≤ freeMax k g + (1/2:ℝ)^k + (1/2:ℝ)^k + (1/2:ℝ)^k := by
  unfold codedWins
  conv_rhs => rw [← expectation_const masks (_ + _)]
  apply Span.mono_E
  intro X
  conv_rhs => rw [← expectation_const ($ᵗ U) (_ + _)]
  apply Span.mono_E
  intro b
  exact code_bound k g b X _ (hf X b)

theorem coded_secure (hs : UniformSIS) (P : Polynomial ℕ) (G : ∀ j, RadixGuess j)
    (hg : ∀ j, SmallFits j (G j) (P.eval j)) (E₁ : ∀ j, Encoder j)
    (he : ∀ᶠ j in Filter.atTop, narrow j (E₁ j)) :
    negligible (fun j ↦ ENNReal.ofReal (codedWins j (G j) (E₁ j))) := by
  have h := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add
    (negligible_ofReal_add (free_negligible hs P G hg) h) h) h)
  filter_upwards [he] with j hj
  exact ENNReal.ofReal_le_ofReal (coded_finite j (G j) (E₁ j) hj)

theorem encodable_bits {l : ℕ} (hl : l + (reserve k + k) ≤ N)
    (readBits : Secret k → Fin l → Bool) (decode : (Fin l → Bool) → (b₀)) :
    encodable k (decode ∘ readBits) := by
  have h : (Finset.univ.image (decode ∘ readBits)).card ≤ 2^l := by
    rw [Finset.image_comp]
    refine Finset.card_image_le.trans (le_trans (Finset.card_le_univ _) ?_)
    simp
  unfold encodable withinCapacity
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hl

theorem reserve_size (hk : 1 ≤ k) :
    reserve k + k = 2 * scale k ^ 3 + 3*k := by
  have hw : w = 2*scale k := by
    have h := radix_size k hk
    unfold radixSize at h
    exact Nat.pow_right_injective (by decide : 1 < 2) h
  rw [reserve,hw,depth]
  ring

def authentic : Encoder k := fun X _ t ↦ phaseLow k t X

theorem authentic_eq (hk : 3 ≤ k) : codedWins k g (authentic k) = dyadicWins k g :=
  supplied_exact k g hk

theorem circular_iff_authentic (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ j, RadixGuess j),
      (∀ j, SmallFits j (G j) (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (codedWins j (G j) (authentic j))) := by
  rw [circular_iff_radix hl,dyadic_iff]
  constructor
  · intro h P G hg
    refine negligible_of_eventuallyLE ?_ (h P G hg)
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    rw [authentic_eq j _ hj]
  intro h P G hg
  refine negligible_of_eventuallyLE ?_ (h P G hg)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  rw [authentic_eq j _ hj]


/-- A sufficient condition. Only the recovery probability has to be retained. -/
def LabelCompression : Prop :=
  ∀ (P : Polynomial ℕ) (G : ∀ j, RadixGuess j), (∀ j, SmallFits j (G j) (P.eval j)) →
    ∃ (Q R₁ : Polynomial ℕ) (G₁ : ∀ j, RadixGuess j) (F₁ : ∀ j, Encoder j) (δ : ℕ → ℝ),
      (∀ j, SmallFits j (G₁ j) (Q.eval j)) ∧
      (∀ᶠ j in Filter.atTop, narrow j (F₁ j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ᶠ j in Filter.atTop, codedWins j (G j) (authentic j) ≤
        ((R₁.eval j : ℕ) : ℝ) * codedWins j (G₁ j) (F₁ j) + δ j

theorem uniform_failure_of_compression (hl : Hard dimension) (hc : LabelCompression)
    (hf : ¬Circular) : ¬UniformSIS := by
  intro hs
  apply hf
  rw [circular_iff_authentic hl]
  intro P G hg
  obtain ⟨Q,R₁,G₁,F₁,δ,hg₁,hn,hd,hb⟩ := hc P G hg
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (scaled R₁ (coded_secure hs Q G₁ hg₁ F₁ hn)) hd)
  filter_upwards [hb] with j hj
  exact ENNReal.ofReal_le_ofReal hj

theorem circular_of_compression (hl : Hard depth) (hc : LabelCompression) : Circular := by
  by_contra hf
  exact uniform_failure_of_compression
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl) hc hf
    (uniformSIS_of_binary hl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
