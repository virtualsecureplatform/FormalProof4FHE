import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyLaw

/-! # The uniform experiment and shifted test budget -/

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

theorem compare_random (σ : Order d k) (F : JointTest k) (b : ℕ) (y : Edge k → Fin (2*b+1)) :
    (𝔼 c : Tape, random k hw c d (query k σ F b y)) ≤
      outerDensity k (inside k σ) F + fullLoss k ℓ := by
  let Y : System k := fun j ↦ (0,noise b y j)
  rw [← cross_density k σ F Y]
  unfold random
  rw [Finset.expect_comm]
  have h (t : extBits) := (abs_le.mp
    (uniform_bound k hw (fun X ↦ query k σ F b y t X = true))).2
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun t _ ↦
    sub_le_iff_le_add'.mp (h t))
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hh
  simp_rw [Finset.expect_comm (Finset.univ : Finset (Big)) (Finset.univ : Finset (Tape))] at hh
  simp only [uniformMean,pure_flag]
  exact hh

theorem query_size (hk : 3 ≤ k) (σ : Order d k) (F : JointTest k) (J : Polynomial ℕ)
    (hf : ∀ t, Builds (systemWires k) {F t} (J.eval k))
    (b : ℕ) (y : Edge k → Fin (2*b+1)) (t : extBits) :
    Builds (systemWires k) {query k σ F b y t} ((injectCost+J).eval k) := by
  let Y : System k := fun j ↦ (0,noise b y j)
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (add_rows_gates k (by omega) Y).series ((hf (zeroFill k σ t)).subst (addRows k Y))

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
