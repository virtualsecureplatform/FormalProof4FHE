import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberGates

/-! # Binary LWE on every fixed assignment of pair parities and exterior bits -/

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

namespace Fiber

variable (p : Pairing k) (v : Secret k)

noncomputable def accept (F : System k → Bool) (r : ℕ) :=
  𝔼 s : Secret k, 𝔼 A, 𝔼 x, flag
    (F (basicRows k A (orient k p v s) (fun j ↦ (integerBox k r x j : T))) = true)

theorem reindex (F : System k → Bool) (r : ℕ) :
    accept k p v F r = disclosedAccept k p.left (fun t ↦
      (F ∘ adjustRows k p (maskOff k p.left v)) ∘ replaceRows k p v t) r := by
  symm
  apply Finset.expect_congr rfl
  intro s _
  let e := maskOff k p.left v
  let σ : Coefficients k ≃ Coefficients k :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.ofBijective (adjust k p e)
      (Finite.injective_iff_bijective.mp (injective k p e)))
  apply Fintype.expect_equiv σ
  intro A
  simp only [Function.comp_apply,replace_eq]
  have h := simulate_rows k p (plug k p v s) A
  simp only [fixed] at h
  simp only [h]
  rfl

set_option maxHeartbeats 500000 in
theorem basic (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Pairing i) (v : Secret i) (F : System i → Bool),
        p.left.card = Amplify.dim i → Builds (systemWires i) {F} (J.eval i) →
        accept i p v F (rootRadius i) ≤ density F + ε i := by
  obtain ⟨ε,hε,h⟩ := Amplify.amplified hl (price+(Paired.price+J))
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi' hk
  intro a b F ha hf
  let e := maskOff i a.left b
  rw [reindex]
  refine (hi' a.left _ ha ?_).trans (add_le_add ?_ le_rfl)
  · intro t
    rw [Polynomial.eval_add]
    have hg : Builds (systemWires i) {F ∘ adjustRows i a e} ((Paired.price+J).eval i) := by
      rw [Polynomial.eval_add]
      simpa only [pull,Set.image_singleton] using!
        (Paired.gates i hk a e).series (hf.subst (adjustRows i a e))
    simpa only [pull,Set.image_singleton] using!
      (gates i hk a b t).series (hg.subst (replaceRows i a b t))
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  let σ := (Equiv.ofBijective _ (bij i a b (maskOff i a.left s))).trans
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (rows_injective i a e)))
  exact (Fintype.expect_equiv σ _ (fun X ↦ flag (F X = true)) (fun _ ↦ rfl)).le

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
