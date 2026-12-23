import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlockScale

/-! # Simultaneous two-view recovery with arbitrary public row placement -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur

theorem placed_carry (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∀ p : Picks i, ∃ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ g X o} (J.eval i)) ∧
        allCarryRisk i g p (rootRadius i) ≤ ε i := by
  obtain ⟨J,ε,hε,h⟩ := placed_short hl hn
  refine ⟨J,ε,hε,?_⟩
  apply (h.and_eventually (eventually_ge_atTop 1)).mono
  rintro i ⟨ht',hi⟩ p
  obtain ⟨g,hg,hd,hp⟩ := ht' p
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i hi]
    rfl
  have hw : quotientWidth i = lowLength i + upperLength i := by
    unfold quotientWidth lowLength upperLength
    omega
  have hq := split_modulus i hi
  have he := join_view_gates i (lowLength i) (upperLength i) rfl hr hq
  refine ⟨g ∘ joinView i (quotientMod i),fun o ↦ ?_,(carry_complete i hq hd g p _).trans hp⟩
  have ht := hg o
  rw [hw] at ht
  simpa only [pull,Set.image_singleton,zero_add] using!
    he.series (ht.subst (joinView i (u := carryMod i) (quotientMod i)))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
