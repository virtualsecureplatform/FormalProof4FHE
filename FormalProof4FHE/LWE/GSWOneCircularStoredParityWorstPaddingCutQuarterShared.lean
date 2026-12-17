import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuarterOrbit

/-! # Bounding a mixture of independent and shared row errors -/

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




namespace Quarter

local notation "Rows" => ShortRows k D
local notation "Tape" => Edge k → Bool × Bool
local notation "Pattern" => Edge k → Bool
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

theorem shared_upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (S K : Finset (Edge i)) (h : Edge i → Bool)
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = Amplify.dim i → clique i U ⊆ S ∪ K →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        shared i f (coarseUnit i) (rootRadius i) S K h ≤ density f + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (Amplify.amplified hl) 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U S K e f hu hs hf
  rw [joint_law i U S K hs]
  apply Finset.expect_le Finset.univ_nonempty
  intro w _
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  have hb := hi' U (fun t _ ↦ rowTable i U e (couple i S r w) (S ∪ K) t) (fun _ ↦ f) hu
    (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hf)
  simpa only [outerDensity,Finset.expect_const Finset.univ_nonempty] using hb

def clean (K : Edges) (w : Secret k) :=
  ∀ j ∈ K, w j.val.1 = true ∨ w j.val.2 = true

noncomputable def mass (K : Edges) := 𝔼 w, flag (clean k K w)

theorem retained (f : (PairRows) → Bool) (d b : ℕ) (S K : Edges) :
    mass k K * rate k f d b S (fun _ ↦ false) ≤
      shared k f d b S K (fun _ ↦ false) := by
  rw [mass,Finset.expect_mul,shared]
  apply Finset.expect_le_expect
  intro w _
  by_cases hw : clean k K w
  · have he : forced k S K (fun _ ↦ false) w = fun _ ↦ false := by
      funext j
      by_cases hj : j ∈ K
      · rcases hw j hj with ha|ha <;> simp [forced,ha]
      simp [forced,hj]
    rw [he,flag,ite_eq_left hw,one_mul]
  rw [flag,ite_eq_right hw,zero_mul]
  unfold rate value
  apply Finset.expect_nonneg
  intro r _
  apply Finset.expect_nonneg
  intro A _
  apply Finset.expect_nonneg
  intro s _
  apply Finset.expect_nonneg
  intro x _
  unfold flag
  split <;> norm_num

end Quarter

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
