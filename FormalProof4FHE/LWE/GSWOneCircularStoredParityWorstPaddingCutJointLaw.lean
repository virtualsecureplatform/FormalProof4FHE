import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointLayout

/-! # Joint comparison of the modified rows and the exterior bits -/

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


abbrev JointTest := Secret k → System k → Bool

def jointTranslation (σ : Order d k) (S : Finset (Fin N)) (G : JointTest k) (b : extBits) :=
  let t := zeroFill k σ b
  G t ∘ addRows k (labelOffset k (knownModel k (maskOff k S t)))

theorem joint_gates (hk : 3 ≤ k) (σ : Order d k) (S : Finset (Fin N))
    (G : JointTest k) (J : Polynomial ℕ)
    (hg : ∀ t, Builds (systemWires k) {G t} (J.eval k)) (b : extBits) :
    Builds (systemWires k) {jointTranslation k σ S G b} ((injectCost+J).eval k) := by
  let t := zeroFill k σ b
  let v := labelOffset k (knownModel k (maskOff k S t))
  rw [Polynomial.eval_add]
  simpa only [jointTranslation,t,v,pull,Set.image_singleton,Function.comp_def] using!
    (add_rows_gates k (by omega) v).series ((hg t).subst (addRows k v))

noncomputable def jointRead (hk : 3 ≤ k) (r : Slots k) (U S : Finset (Fin N))
    (G : JointTest k) (u : Secret k → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ outputValue k (G (maskOff k U (u s (equations k A s e))))
    (omitInternal k S A s e))

noncomputable def jointIndependent (U : Finset (Fin N)) (G : JointTest k) :=
  𝔼 s : Secret k, uniformMean k (G (maskOff k U s))

theorem joint_real (hk : 3 ≤ k) (r : Slots k) (σ : Order d k) (S : Finset (Fin N))
    (hs : inside k σ ⊆ S) (G : JointTest k) :
    exteriorMean k hk r σ (jointTranslation k σ S G) =
      jointRead k hk r (inside k σ) S G (fun s _ ↦ s) := by
  apply row_congr
  intro s e
  let t := maskOff k (inside k σ) s
  let H := fun A ↦ outputValue k (G t) (omitInternal k S A s e)
  let v := knownModel k (maskOff k S s)
  refine Fintype.expect_equiv (Equiv.subRight (labelShift k v)) _ H ?_
  intro C
  simp only [jointTranslation,zero_disclose,mask_twice k _ _ hs]
  change outputValue k (G t) (addRows k (labelOffset k v) (plainCut k C s e)) = _
  rw [label_simulate]
  unfold v
  rw [subset_model]
  rfl

theorem joint_uniform (σ : Order d k) (S : Finset (Fin N)) (G : JointTest k) :
    (𝔼 b, uniformMean k (jointTranslation k σ S G b)) = jointIndependent k (inside k σ) G := by
  rw [← disclose_uniform k σ]
  apply Finset.expect_congr rfl
  intro s _
  simp only [jointTranslation,zero_disclose]
  let t := maskOff k (inside k σ) s
  let v := labelOffset k (knownModel k (maskOff k S t))
  exact Fintype.expect_equiv (Equiv.addRight v) (outputValue k (G t ∘ addRows k v))
    (outputValue k (G t)) (fun _ ↦ rfl)

theorem joint_secret_hard {dim : ℕ → ℕ} (hl : Hard dim) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (U S : Finset (Fin (dimension i))) (G : JointTest i),
        U.card = dim i → U ⊆ S → (∀ t, Builds (systemWires i) {G t} (J.eval i)) →
        |jointRead i hk r U S G (fun s _ ↦ s) - jointIndependent i U G| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := exterior_secure hl (injectCost+J)
  refine ⟨ε,hε,?_⟩
  intro i hk r U S G hu hs hg
  obtain ⟨σ,hσ⟩ := layout_subset i U hu
  subst U
  rw [← joint_real i hk r σ S hs,← joint_uniform i σ S]
  exact h i hk r σ _ (joint_gates i hk σ S G J hg)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
