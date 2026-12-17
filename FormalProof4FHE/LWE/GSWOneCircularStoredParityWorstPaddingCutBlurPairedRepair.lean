import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedSecurity

/-! # Upper row translations chosen using disclosed bits and low rows -/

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

noncomputable def repaired (a : Layout k m) (C : Finset (Fin N)) (c : Fin N → Fin n)
    (P : Info k n → LowPlan k (carryMod k)) (f : Tr → Bool) :=
  prob k a (fun s z ↦ f ∘ changeUpper k (P (joint k C c s z))) (coarseUnit k) (rootRadius k)

theorem repair_bound (hl : Hard dimension) (K J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (m n : ℕ) (a : Layout i m) (C : Finset (Fin (dimension i)))
        (c : Fin (dimension i) → Fin n) (P : Info i n → LowPlan i (carryMod i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        C ⊆ a.U → 12 * Amplify.dim i ≤ C.card → n ≤ Amplify.dim i →
        (∀ v, PlanSize i (lowLength i) (upperLength i) (K.eval i) (P v)) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |repaired i a C c P f - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := leak_secure hl (planBudget K + J)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi' hk
  intro m n a C c P f hC ha hn hp hf
  have hr : radixSize i = 2^(upperLength i) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i hk]
    rfl
  have hb := hi' m n a C c (fun v ↦ f ∘ changeUpper i (P v)) hC ha hn (by
    intro v
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      (plan_gates i _ hr (P v) K (hp v)).series (hf.subst (changeUpper i (P v))))
  simpa only [repaired,ideal,plan_density,Finset.expect_const Finset.univ_nonempty] using hb

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
