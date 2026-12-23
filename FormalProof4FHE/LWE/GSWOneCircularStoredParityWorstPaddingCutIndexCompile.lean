import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexLaw

/-! # Compiling a test at a different LWE index -/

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

local notation "SmallBatch" => BatchTranscript R d M
local notation "PaddingCoins" => extBits × Masks (modulus ℓ) (N-d) M
theorem cross_exterior_compile (hk : ww ≤ width ℓ) (r : Places) (σ : Order d k)
    (F : extBits → System k → Bool) (J : Polynomial ℕ)
    (hf : ∀ b, Builds (systemWires k) {F b} (J.eval k)) :
    Mixture (batch (modulus ℓ) d M (width ℓ)) (cross_exteriorTest k hk r σ F)
      ((N+1)*M*width ℓ*width ℓ + J.eval k) := by
  let coins : ProbComp (PaddingCoins) := do
    let y ← $ᵗ extBits
    let B ← $ᵗ Masks (modulus ℓ) (N-d) M
    pure (y,B)
  let f := fun (c : PaddingCoins) (X : SmallBatch) ↦
    F c.1 (cross_unlabelled k hk r (Dimension.expand σ c X))
  have he : cross_exteriorTest k hk r σ F = fun x ↦ coins >>= fun t ↦ pure (f t x) := by
    funext x
    simp only [cross_exteriorTest,Prefix.padWith,disclose,Equiv.symm_apply_apply,
      coins,bind_assoc,f,Dimension.expand]
    rfl
  rw [he]
  apply of_coins coins f
  intro c
  have h : Builds (batch (modulus ℓ) N M (width ℓ))
      {F c.1 ∘ cross_unlabelled k hk r} (J.eval k) := by
    simpa only [pull,Set.image_singleton,zero_add] using!
      (cross_unlabelled_gates k hk r).series ((hf c.1).subst (cross_unlabelled k hk r))
  have hu := h.subst (Dimension.expand σ c)
  unfold pull at hu
  rw [Set.image_singleton] at hu
  exact (Dimension.prep σ (show modulus ℓ = 2^width ℓ by unfold modulus width; rfl) c).series hu

local notation "CInput" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input
local notation "Cinputs" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs
local notation "Ccost" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost
local notation "Cbudget" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.budget

theorem cross_reduce (hk : ww ≤ width ℓ) (r : Places) (σ : Order (dimension ℓ) k)
    (F : Prediction.Bits (dimension k - dimension ℓ) → System k → Bool) (J : Polynomial ℕ)
    (hf : ∀ b, Builds (systemWires k) {F b} (J.eval k)) :
    ∃ f : CInput dimension ℓ → Bool, Builds (Cinputs dimension ℓ) {f} ((N+1)*M*width ℓ*width ℓ + J.eval k) ∧
      |cross_exteriorMean k hk r σ F - (𝔼 b, uniformMean k (F b))| ≤ Ccost dimension ℓ f := by
  rw [cross_exterior_gap]
  let L := binary (dimension ℓ) M (narrow ℓ)
  obtain ⟨f,hf',he⟩ := fix _ (cross_exterior_compile k hk r σ F J hf)
    (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
  refine ⟨f,hf',?_⟩
  unfold Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost
  rw [advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
  exact he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
