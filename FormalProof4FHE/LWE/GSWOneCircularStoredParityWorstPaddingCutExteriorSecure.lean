import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorLaw

/-! # Circuit security under binary LWE at the hidden dimension -/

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


open Tangent.Clique.Direct.MaskCell.Block
local notation "SmallBatch" => BatchTranscript (ZMod Q₀) d M₀
local notation "PaddingCoins" => extBits × Masks Q₀ (N-d) M₀

theorem exterior_compile (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (F : extBits → System k → Bool) (J : Polynomial ℕ)
    (hf : ∀ b, Builds (systemWires k) {F b} (J.eval k)) :
    Mixture (batch Q₀ d M₀ (width k)) (exteriorTest k hk r σ F)
      ((N+1)*M₀*width k*width k + (injectCost+J).eval k) := by
  let coins : ProbComp (PaddingCoins) := do
    let y ← $ᵗ extBits
    let B ← $ᵗ Masks Q₀ (N-d) M₀
    pure (y,B)
  let f := fun (c : PaddingCoins) (X : SmallBatch) ↦
    F c.1 (baseRows k hk r (Dimension.expand σ c X))
  have he : exteriorTest k hk r σ F = fun x ↦ coins >>= fun t ↦ pure (f t x) := by
    funext x
    simp only [exteriorTest,Prefix.padWith,disclose,Equiv.symm_apply_apply,
      coins,bind_assoc,f,Dimension.expand]
    rfl
  rw [he]
  apply of_coins coins f
  intro c
  have h := with_cut_gates k hk r (fun _ ↦ false) (F c.1) J (hf c.1)
  have hu := h.subst (Dimension.expand σ c)
  unfold pull at hu
  rw [Set.image_singleton] at hu
  exact (Dimension.prep σ (show modulus k = 2^width k by unfold modulus width; rfl) c).series hu

local notation "CInput" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input
local notation "Cinputs" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs
local notation "Ccost" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost
local notation "Cbudget" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.budget

theorem exterior_reduce (dim : ℕ → ℕ) (hk : 3 ≤ k) (r : Slots k) (σ : Order (dim k) k)
    (F : Prediction.Bits (dimension k - dim k) → System k → Bool) (J : Polynomial ℕ)
    (hf : ∀ b, Builds (systemWires k) {F b} (J.eval k)) :
    ∃ f : CInput dim k → Bool, Builds (Cinputs dim k) {f} ((Cbudget (injectCost+J)).eval k) ∧
      |exteriorMean k hk r σ F - (𝔼 b, uniformMean k (F b))| ≤ Ccost dim k f := by
  rw [exterior_gap]
  let L := binary (dim k) M₀ (narrow k)
  obtain ⟨f,hf',he⟩ := fix _ (exterior_compile k hk r σ F J hf)
    (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
  obtain ⟨g,hg,hg'⟩ := extendSamples (narrow k) (Nat.le_add_right M₀ M₀) f hf'
  refine ⟨g,hg.budget ?_,?_⟩
  · rw [Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.budget_eval]
    omega
  · unfold Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost
    rw [← hg',advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
    exact he

private theorem maxExterior (dim : ℕ → ℕ) (b : ℕ) :
    ∃ G : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dim k → Bool, Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dim k) {G} b ∧
      ∀ H, Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dim k) {H} b → Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dim k H ≤ Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dim k G := by
  let U := Finset.univ.filter (fun H ↦ Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dim k) {H} b)
  have hn : U.Nonempty := by
    exact ⟨fun _ ↦ false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Builds.constant _ false).budget (Nat.zero_le _)⟩⟩
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image U (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dim k) hn
  exact ⟨g,(Finset.mem_filter.mp hg).2,fun f hf ↦ hm f
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)⟩


theorem exterior_secure {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (σ : Order (dim i) i)
        (F : Prediction.Bits (dimension i - dim i) → System i → Bool),
        (∀ b, Builds (systemWires i) {F b} (J.eval i)) →
        |exteriorMean i hk r σ F - (𝔼 b, uniformMean i (F b))| ≤ ε i := by
  choose G hg hm using fun i ↦ maxExterior i dim ((Cbudget (injectCost+J)).eval i)
  refine ⟨fun i ↦ Ccost dim i (G i),hl _ G hg,?_⟩
  intro i hk r σ F hf
  obtain ⟨f,hf',ht⟩ := exterior_reduce i dim hk r σ F J hf
  exact ht.trans (hm i f hf')

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
