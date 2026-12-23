import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPunctureModel

/-! # Coupling a candidate bit and its complement through the same uniform experiment -/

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


abbrev BitProbe := Secret k → Bool → System k → Bool

def punctureTest (σ : Order d k) (p : Fin (N-d)) (G : BitProbe k) (b : extBits) :=
  let t := knownPart k σ p b
  G t (b p) ∘ addRows k (labelOffset k (knownModel k t))

theorem puncture_gates (hk : 3 ≤ k) (σ : Order d k) (p : Fin (N-d))
    (G : BitProbe k) (J : Polynomial ℕ)
    (hg : ∀ t a, Builds (systemWires k) {G t a} (J.eval k)) (b : extBits) :
    Builds (systemWires k) {punctureTest k σ p G b} ((injectCost+J).eval k) := by
  let t := knownPart k σ p b
  let v := labelOffset k (knownModel k t)
  rw [Polynomial.eval_add]
  simpa only [punctureTest,t,v,pull,Set.image_singleton,Function.comp_def] using!
    (add_rows_gates k (by omega) v).series ((hg t (b p)).subst (addRows k v))

noncomputable def punctureMean (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (p : Fin (N-d)) (G : BitProbe k) :=
  rowMean k hk r (fun s e A ↦ outputValue k
    (G (knownPart k σ p (disclose k σ s)) (s (σ (.inr p)))) (punctured k σ p A s e))

theorem puncture_law (hk : 3 ≤ k) (r : Slots k) (σ : Order d k)
    (p : Fin (N-d)) (G : BitProbe k) :
    exteriorMean k hk r σ (punctureTest k σ p G) = punctureMean k hk r σ p G := by
  apply row_congr
  intro s e
  let t := knownPart k σ p (disclose k σ s)
  let H := fun A ↦ outputValue k (G t (s (σ (.inr p)))) (punctured k σ p A s e)
  refine Fintype.expect_equiv (Equiv.subRight (labelShift k (knownModel k t))) _ H ?_
  intro C
  change outputValue k (G t (s (σ (.inr p))))
    (addRows k (labelOffset k (knownModel k t)) (plainCut k C s e)) = _
  rw [label_simulate]
  unfold t
  rw [puncture_model]
  rfl

def swapBit (G : BitProbe k) : BitProbe k := fun t a ↦ G t (!a)

def invertAt (p : Fin n) (b : Prediction.Bits n) := Function.update b p (!b p)

theorem invert_twice (p : Fin n) : Function.Involutive (invertAt p) := by
  intro b
  simp [invertAt]

theorem puncture_uniform (σ : Order d k) (p : Fin (N-d)) (G : BitProbe k) :
    (𝔼 b, uniformMean k (punctureTest k σ p G b)) =
      𝔼 b, uniformMean k (punctureTest k σ p (swapBit k G) b) := by
  refine Fintype.expect_equiv (invert_twice p).toPerm _ _ ?_
  intro b
  change _ = uniformMean k (punctureTest k σ p (swapBit k G) (invertAt p b))
  simp [punctureTest,swapBit,knownPart,invertAt]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
