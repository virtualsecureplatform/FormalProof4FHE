import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyTest

/-! # Compiling projection and the expanded rows into Boolean circuits -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
theorem project_gates (hk : ww ≤ width ℓ) :
    Builds (batch (modulus ℓ) N E₀ (width ℓ)) (pull (project k hk) (systemWires k)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,h,rfl⟩
  rcases h with h|h
  · obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨(some i,slot j,⟨a.val,lt_of_lt_of_le a.isLt hk⟩),
      funext fun X ↦ (cross_trim_bit k hk (X.1 i (slot j)) a).symm⟩
  obtain ⟨j,a,rfl⟩ := Set.mem_iUnion.mp h
  exact ⟨(none,slot j,⟨a.val,lt_of_lt_of_le a.isLt hk⟩),
    funext fun X ↦ (cross_trim_bit k hk (X.2 (slot j)) a).symm⟩


noncomputable def price (k ℓ : ℕ) :=
  (dimension k+1)*Fintype.card (Edge k)*width ℓ*
    ((count ℓ + count ℓ)*(0+adder (width ℓ)))

theorem expand_gates (hk : ww ≤ width ℓ) (c : Tape) :
    Builds raw (pull (expandRows k hk c) (systemWires k)) (price k ℓ) := by
  have hx : BatchSize raw (width ℓ) (fun X : Big ↦ X) 0 := by
    constructor
    · intro i j
      apply Builds.wires
      rintro _ ⟨a,rfl⟩
      exact ⟨(some i,j,a),rfl⟩
    intro j
    apply Builds.wires
    rintro _ ⟨a,rfl⟩
    exact ⟨(none,j,a),rfl⟩
  have ht := (bundle (recycled (show modulus ℓ = 2^width ℓ by unfold modulus width; rfl) hx c)).series
    ((project_gates k hk).subst (fun X ↦ Recycle.recycle X c))
  simpa only [pull,Set.image_image,Function.comp_def,add_zero,price,expandRows] using! ht

local notation "SmallBatch" => BatchTranscript R d M
local notation "PaddingCoins" => extBits × Masks (modulus ℓ) (N-d) M
theorem compile (hk : ww ≤ width ℓ) (r : Tape) (σ : Order d k)
    (F : extBits → System k → Bool) (J : Polynomial ℕ)
    (hf : ∀ b, Builds (systemWires k) {F b} (J.eval k)) :
    Mixture (batch (modulus ℓ) d M (width ℓ)) (experiment k hk r σ F)
      ((N+1)*M*width ℓ*width ℓ + (price k ℓ + J.eval k)) := by
  let coins : ProbComp (PaddingCoins) := do
    let y ← $ᵗ extBits
    let B ← $ᵗ Masks (modulus ℓ) (N-d) M
    pure (y,B)
  let f := fun (c : PaddingCoins) (X : SmallBatch) ↦
    F c.1 (expandRows k hk r (Dimension.expand σ c X))
  have he : experiment k hk r σ F = fun x ↦ coins >>= fun t ↦ pure (f t x) := by
    funext x
    simp only [experiment,Prefix.padWith,disclose,Equiv.symm_apply_apply,
      coins,bind_assoc,f,Dimension.expand]
    rfl
  rw [he]
  apply of_coins coins f
  intro c
  have h : Builds (batch (modulus ℓ) N M (width ℓ))
      {F c.1 ∘ expandRows k hk r} (price k ℓ + J.eval k) := by
    simpa only [pull,Set.image_singleton] using!
      (expand_gates k hk r).series ((hf c.1).subst (expandRows k hk r))
  have hu := h.subst (Dimension.expand σ c)
  unfold pull at hu
  rw [Set.image_singleton] at hu
  exact (Dimension.prep σ (show modulus ℓ = 2^width ℓ by unfold modulus width; rfl) c).series hu

local notation "CInput" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input
local notation "Cinputs" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs
local notation "Ccost" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost
local notation "Cbudget" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.budget

theorem reduce (hk : ww ≤ width ℓ) (r : Tape) (σ : Order (dimension ℓ) k)
    (F : Prediction.Bits (dimension k - dimension ℓ) → System k → Bool) (J : Polynomial ℕ)
    (hf : ∀ b, Builds (systemWires k) {F b} (J.eval k)) :
    ∃ f : CInput dimension ℓ → Bool, Builds (Cinputs dimension ℓ) {f} ((N+1)*M*width ℓ*width ℓ + (price k ℓ + J.eval k)) ∧
      |actual k hk r σ F - random k hk r (dimension ℓ) F| ≤ Ccost dimension ℓ f := by
  rw [gap]
  let L := binary (dimension ℓ) M (narrow ℓ)
  obtain ⟨f,hf',he⟩ := fix _ (compile k hk r σ F J hf)
    (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
  refine ⟨f,hf',?_⟩
  unfold Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost
  rw [advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
  exact he

end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
