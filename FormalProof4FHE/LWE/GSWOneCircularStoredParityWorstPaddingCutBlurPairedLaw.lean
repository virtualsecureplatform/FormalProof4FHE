import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedGates

/-! # LWE with the exterior bits and a disjoint family of XOR hints -/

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

variable (p : Pairing k)

noncomputable def accept (F : JointTest k) (r : ℕ) :=
  𝔼 s : Secret k, 𝔼 A, 𝔼 x, flag
    (F (hint k p s) (basicRows k A s (fun j ↦ (integerBox k r x j : T))) = true)

noncomputable def reference {α : Type} [Fintype α] (F : Secret k → α → Bool) :=
  𝔼 s : Secret k, density (F (hint k p s))

theorem reindex (F : JointTest k) (r : ℕ) :
    accept k p F r = disclosedAccept k p.left (fun t ↦ F t ∘ adjustRows k p t) r := by
  symm
  apply Fintype.expect_equiv (twice k p).toPerm
  intro x
  let e := maskOff k p.left x
  let σ : Coefficients k ≃ Coefficients k :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.ofBijective (adjust k p e)
      (Finite.injective_iff_bijective.mp (injective k p e)))
  apply Fintype.expect_equiv σ
  intro A
  simp only [Function.comp_apply,simulate_rows,hint,Function.Involutive.coe_toPerm,twice k p x]
  rfl

theorem ref_eq {α : Type} [Fintype α] (F : Secret k → α → Bool) :
    reference k p F = outerDensity k p.left F := by
  exact Fintype.expect_equiv (twice k p).toPerm _ _ (fun _ ↦ rfl)

set_option maxHeartbeats 500000 in
theorem basic (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (p : Pairing i) (F : JointTest i),
        p.left.card = Amplify.dim i → (∀ t, Builds (systemWires i) {F t} (J.eval i)) →
        accept i p F (rootRadius i) ≤ reference i p F + ε i := by
  obtain ⟨ε,hε,h⟩ := Amplify.amplified hl (price+J)
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with i hi' hk
  intro a F ha hf
  rw [reindex,ref_eq]
  refine (hi' a.left _ ha ?_).trans (add_le_add ?_ le_rfl)
  · intro t
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      (gates i hk a t).series ((hf t).subst (adjustRows i a t))
  apply Finset.expect_le_expect
  intro s _
  let t := maskOff i a.left s
  let σ := Equiv.ofBijective (adjustRows i a t)
    (Finite.injective_iff_bijective.mp (rows_injective i a t))
  exact (Fintype.expect_equiv σ (fun X ↦ flag (F t (adjustRows i a t X) = true))
    (fun X ↦ flag (F t X = true)) (fun _ ↦ rfl)).le

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
