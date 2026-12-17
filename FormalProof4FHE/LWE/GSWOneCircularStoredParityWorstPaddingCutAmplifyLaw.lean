import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyPrice

/-! # Real acceptance after expansion with exterior bits disclosed -/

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



namespace Amplify
open Mini.Remix
variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Full" => BatchTranscript R N E₀
local notation "Tape" => Recycle.Coins M E₀
local notation "slot" => Fintype.equivFin (Edge k)
local notation "Vec" => Recycle.Vec (modulus ℓ) N
local notation "Col" => Recycle.Col (modulus ℓ) N
local notation "wide" => width ℓ
local notation "raw" => batch (modulus ℓ) N M (width ℓ)
local notation "Thin" => ProbComp.sampleIID M (narrow ℓ)
local notation "noise" => fun (b : ℕ) (x : Edge k → Fin (2*b+1)) (j : Edge k) ↦ (integerBox k b x j : T)

variable (hw : (width k - cutoff k)+(width k - cutoff k) ≤ width ℓ)

open Mini.Remix.Roll.Wet (exchange supported)

noncomputable def query (σ : Order d k) (F : JointTest k) (b : ℕ)
    (y : Edge k → Fin (2*b+1)) (t : extBits) := shiftTest k b y (F (zeroFill k σ t))

theorem compare_real (σ : Order d k) (F : JointTest k) (r : ℕ) :
    disclosedAccept k (inside k σ) F r ≤
      (𝔼 c : Tape, 𝔼 y, actual k hw c σ (query k σ F (r+radius ℓ) y)) +
        toll k r (radius ℓ) + maskLoss k ℓ := by
  unfold disclosedAccept actual query
  simp only [← Mini.Remix.Roll.Wet.exchange,zero_disclose]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  have hn {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (b : ℝ) :
      (𝔼 x, f x) + b = 𝔼 x, (f x + b) := by
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [hn,hn]
  apply Finset.expect_le_expect
  intro s _
  have hm (f : (Err) → ℝ) (b : ℝ) :
      expectation Thin f + b = expectation Thin (fun e ↦ f e + b) := by
    rw [expectation_add,expectation_const]
  rw [hm,hm]
  conv_lhs => rw [← expectation_const Thin (𝔼 A, 𝔼 x, flag (F (maskOff k (inside k σ) s) (basicRows k A s (noise r x)) = true))]
  apply Mini.Remix.Roll.Wet.supported
  intro e he
  have ht := real_row k hw s e he (F (maskOff k (inside k σ) s)) r
  rw [Finset.expect_comm (s := (Finset.univ : Finset (Recycle.Table Vec M)))
    (t := (Finset.univ : Finset (Tape)))] at ht
  simp_rw [Finset.expect_comm (Finset.univ : Finset (Recycle.Table Vec M))
    (Finset.univ : Finset (Edge k → Fin (2*(r+radius ℓ)+1)))] at ht
  exact ht

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
