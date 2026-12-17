import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutNative

/-! # Uniformity of selected full rows including the bodies -/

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

def selectedSystem (hk : 3 ≤ k) (r : Slots k) : Batch k →+ System k where
  toFun := unlabelled k hk r
  map_zero' := by
    funext j
    refine Prod.ext ?_ ?_
    · funext i; exact map_zero (trim k hk)
    exact map_zero (trim k hk)
  map_add' X Y₁ := by
    funext j
    refine Prod.ext ?_ ?_
    · funext i; exact map_add (trim k hk) _ _
    exact map_add (trim k hk) _ _

theorem selected_system_onto (hk : 3 ≤ k) (r : Slots k) :
    Function.Surjective (selectedSystem k hk r) := by
  intro X
  obtain ⟨A,hA⟩ := selected_onto k hk r (fun j ↦ (X j).1)
  let z := fun j ↦ ((X j).2.val : R)
  refine ⟨(A,Function.extend r z 0),?_⟩
  funext j
  refine Prod.ext (congrFun hA j) ?_
  change trim k hk (Function.extend r z 0 (r j)) = _
  rw [r.injective.extend_apply]
  simp only [z,map_natCast,ZMod.natCast_zmod_val]

theorem selected_system_uniform (hk : 3 ≤ k) (r : Slots k) (F : System k → ℝ) :
    (𝔼 X : Batch k, F (unlabelled k hk r X)) = 𝔼 A, F A := by
  let f := selectedSystem k hk r
  have h (A : System k) : (𝔼 C, F (f C)) = 𝔼 C, F (@Add.add (System k) _ (f C) A) := by
    obtain ⟨E,rfl⟩ := selected_system_onto k hk r A
    symm
    apply Fintype.expect_equiv (Equiv.addRight E)
    intro C
    exact congrArg F (map_add f C E).symm
  calc
    _ = 𝔼 A : System k, 𝔼 C, F (@Add.add (System k) _ (f C) A) := by
      simp_rw [← h]
      rw [Finset.expect_const Finset.univ_nonempty]
      rfl
    _ = _ := by
      rw [Finset.expect_comm]
      have ht (C : Batch k) : (𝔼 A, F (@Add.add (System k) _ (f C) A)) = 𝔼 A, F A :=
        Fintype.expect_equiv (Equiv.addLeft (f C)) _ _ (fun _ ↦ rfl)
      simp_rw [ht]
      rw [Finset.expect_const Finset.univ_nonempty]

def baseRows (hk : 3 ≤ k) (r : Slots k) : Batch k → System k :=
  injectCut k (fun _ ↦ false) ∘ unlabelled k hk r

theorem base_uniform (hk : 3 ≤ k) (r : Slots k) (F : System k → ℝ) :
    (𝔼 X : Batch k, F (baseRows k hk r X)) = 𝔼 A, F A := by
  refine (selected_system_uniform k hk r (F ∘ injectCut k (fun _ ↦ false))).trans ?_
  let d : System k := fun j ↦ (incident k j,0)
  apply Fintype.expect_equiv (Equiv.subRight d)
  intro X
  rfl

noncomputable def nativeMean (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) : ℝ :=
  (probOutput (LearningWithErrors.distr (binary N M (narrow k)) >>= fun X ↦
    pure (F (baseRows k hk r X))) true).toReal

noncomputable def uniformMean (F : System k → Bool) : ℝ :=
  𝔼 X, (probOutput (pure (F X) : ProbComp Bool) true).toReal

theorem native_uniform_gap (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) :
    |nativeMean k hk r F - uniformMean k F| =
      LearningWithErrors.realAdvantage (binary N M (narrow k))
        (fun X ↦ pure (withCut k hk r (fun _ ↦ false) F X)) := by
  rw [advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage LearningWithErrors.realExperiment
    LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary N M (narrow k)) = ($ᵗ Batch k) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card]
  unfold uniformMean
  rw [← base_uniform k hk r (fun X ↦ (probOutput (pure (F X) : ProbComp Bool) true).toReal)]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
