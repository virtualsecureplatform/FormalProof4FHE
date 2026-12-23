import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutNativeGates

/-! # Binary LWE handles the decoupled block for every independent labelling -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

theorem inject_native (hk : 3 ≤ k) (r : Slots k) (v : Edge k → Bool)
    (s : Secret k) (A : Pad k) (e : Body k) :
    injectCut k v (unlabelled k hk r (A,binaryEmbed s ᵥ* A + e)) =
      cutSystem k (selected k hk r A) s (fun j ↦ trim k hk (e (r j))) v := by
  funext j
  refine Prod.ext rfl ?_
  simp only [injectCut,unlabelled,cutSystem,sample_phase]
  rw [add_sub_right_comm]
  rfl

theorem inject_normal (hk : 3 ≤ k) (r : Slots k) (v : Edge k → Bool)
    (s : Secret k) (A : Pad k) (e : Body k) (U : Square) (hu : IsUnit U) (x : VectorT) :
    let C := (normalEquiv k U hu).symm (selected k hk r A)
    cutNormalize k U C (firstBody k U x s)
      (cutBody k C x (fun j ↦ trim k hk (e (r j))) v) =
    injectCut k v (unlabelled k hk r (A,binaryEmbed s ᵥ* A + e)) := by
  dsimp only
  rw [cut_normalized k U hu,inject_native]
  exact congrArg (fun C ↦ cutSystem k C s (fun j ↦ trim k hk (e (r j))) v)
    ((normalEquiv k U hu).apply_symm_apply _)

private theorem bestDual (b : ℕ) :
    ∃ G : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dimension k → Bool, Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dimension k) {G} b ∧
      ∀ H, Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dimension k) {H} b → Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dimension k H ≤ Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dimension k G := by
  let U := Finset.univ.filter (fun H ↦ Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dimension k) {H} b)
  have hn : U.Nonempty := by
    exact ⟨fun _ ↦ false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Builds.constant _ false).budget (Nat.zero_le _)⟩⟩
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image U (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dimension k) hn
  exact ⟨g,(Finset.mem_filter.mp hg).2,fun f hf ↦ hm f
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)⟩

theorem independent_cut_secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (v : Edge i → Bool) (F : System i → Bool),
        Builds (systemWires i) {F} (J.eval i) →
        LearningWithErrors.realAdvantage (binary (dimension i) (count i) (narrow i))
          (fun X ↦ pure (withCut i hk r v F X)) ≤ ε i := by
  choose G hg hm using fun i ↦ bestDual i ((injectCost+J).eval i)
  refine ⟨fun i ↦ Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dimension i (G i),hl (injectCost+J) G hg,?_⟩
  intro i hk r v F hf
  let H := withCut i hk r v F
  have hh : Mixture (batch (modulus i) (dimension i) (count i) (width i))
      (fun X ↦ pure (H X)) ((injectCost+J).eval i) :=
    ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ H,fun _ ↦ zero_le_one,by simp,
      fun _ ↦ with_cut_gates i hk r v F J hf,fun X ↦ by simp⟩
  obtain ⟨f,hf',ha⟩ := Correction.Affine.Lossy.Gates.padded (narrow i) _ hh
  exact ha.trans (hm i f hf')

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
