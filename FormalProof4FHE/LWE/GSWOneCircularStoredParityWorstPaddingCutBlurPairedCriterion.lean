import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedRepair

/-! # Sufficient condition for the original fresh-key game using paired hints -/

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




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

def Repairable : Prop :=
  ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ∃ (m n : ℕ) (a : Layout i m) (C : Finset (Fin (dimension i)))
        (c : Fin (dimension i) → Fin n) (P : Info i n → LowPlan i (carryMod i)),
        C ⊆ a.U ∧ 12 * Amplify.dim i ≤ C.card ∧ n ≤ Amplify.dim i ∧
        (∀ v, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P v)) ∧
        1 ≤ ((R.eval i : ℕ):ℝ) *
          (genuineReject i f (coarseUnit i) (rootRadius i) + repaired i a C c P f)

theorem circular_of_repairable (hl : Hard dimension) (hs : Repairable) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨K,R,hR⟩ := hs J
  obtain ⟨ε,hε,h⟩ := repair_bound hl K J
  refine ⟨2*R,?_⟩
  filter_upwards [hR,h,eventually_small (scaled (2*R) hε)] with i hi' ht he
  intro f hf
  obtain ⟨m,n,a,C,c,P,hC,ha,hn,hp,hx⟩ := hi' f hf
  have hb := (abs_le.mp (ht m n a C c P f hC ha hn hp hf)).2
  have hh := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (R.eval i))
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  linarith only [hh,hx,he]

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
