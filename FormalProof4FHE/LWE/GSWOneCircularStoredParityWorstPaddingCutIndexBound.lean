import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexJoint

/-! # An exterior disclosure bound from the original LWE family -/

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

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M


theorem sub_outer (hl : Hard dimension) : OuterBound hiddenSize := by
  intro J
  obtain ⟨ε,hε,h⟩ := cross_secure hl (injectCost+J)
  refine ⟨_,negligible_ofReal_add hε box_slack_small,?_⟩
  filter_upwards [eventually_ge_atTop 3,sub_below] with i hk hi
  intro U F hu hf
  obtain ⟨a⟩ := sub_places i
  obtain ⟨σ,hσ⟩ := layout_subset i U hu
  subst U
  have hw := sub_width i (by omega)
  apply disclosed_bound i _ F (ε i)
  refine (cross_basic_event_transfer i hw hi a (rootRadius i)
    (fun s X ↦ F (maskOff i (inside i σ) s) X = true)).trans ?_
  refine le_trans ?_ (expectation_const (boxLaw i (rootRadius i+(narrowPrecision i+0))) _).le
  apply Span.mono_E
  intro x
  rw [cross_disclosed]
  let Y : System i := fun j ↦ (0,unpackBox i x j)
  have ht := h i hw a σ (fun b ↦ F (zeroFill i σ b) ∘ addRows i Y) (by
    intro b
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      (add_rows_gates i (by omega) Y).series ((hf (zeroFill i σ b)).subst (addRows i Y)))
  rw [cross_density] at ht
  exact sub_le_iff_le_add'.mp (abs_le.mp ht).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
