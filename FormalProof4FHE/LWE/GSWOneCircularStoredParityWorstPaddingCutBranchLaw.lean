import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBranch

/-! # Law of a branch on a public residue class and a secret assignment -/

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

theorem label_residues (hk : 1 ≤ k) (C : Coefficients k) (s : Secret k) (e : NoiseT)
    (v : Edge k → Bool) :
    sameResidues k (cutSystem k C s e v) (plainCut k C s e) := by
  refine ⟨fun _ _ ↦ rfl,?_⟩
  intro j
  cases h : v j <;> simp [cutSystem,plainCut,h,folded_half k hk]

abbrev Rule := Secret k → System k → Edge k → Bool

def branchRule (a : CutBranch k) : Rule k :=
  fun s X j ↦ xor (s (a.pivot j)) (a.label X j)

noncomputable def reward (R₁ : Rule k) (F : System k → Bool) (s : Secret k)
    (e : NoiseT) (C : Coefficients k) :=
  outputValue k F (cutSystem k C s e (R₁ s (plainCut k C s e)))

noncomputable def branchDiff (a : CutBranch k) (F : System k → Bool)
    (s : Secret k) (e : NoiseT) (C : Coefficients k) :=
  (if CutBranch.active k a s (plainCut k C s e) then reward k (branchRule k a) F s e C else 0) -
    (if face k a.mask a.value s then uniformMean k (guarded k a F) else 0)

theorem branch_law (hk : 1 ≤ k) (a : CutBranch k) (F : System k → Bool)
    (b : ℕ) (ha : CutBranch.ready k a b) (s : Secret k) (e : NoiseT) :
    (𝔼 C, (if face k a.mask a.value s then outputValue k (branchTest k a F)
      (plainCut k C s e) - uniformMean k (branchTest k a F) else 0)) =
      𝔼 C, branchDiff k a F s e C := by
  by_cases h : face k a.mask a.value s
  · have hg (X : System k) : outputValue k (branchTest k a F) X =
        outputValue k (guarded k a F) (pivotRows k a.pivot a.label X) := rfl
    have hu : uniformMean k (branchTest k a F) = uniformMean k (guarded k a F) :=
      uniform_change k _ _ (pivot_injective k hk _ _ ha.2.1)
    simp only [h,ite_true,hg,hu,Finset.expect_sub_distrib,branchDiff,CutBranch.active,true_and]
    rw [star_law k hk a.pivot a.label ha.2.1]
    apply congrArg (fun z : ℝ ↦ z - 𝔼 _ : Coefficients k, uniformMean k (guarded k a F))
    apply Finset.expect_congr rfl
    intro C _
    rw [guarded_value,ha.1 _ _ (label_residues k hk C s e _)]
    rfl
  simp only [h,ite_false,branchDiff,CutBranch.active,false_and,sub_zero]

theorem branch_secure (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (a : CutBranch i) (F : System i → Bool),
        CutBranch.ready i a (P.eval i) → Builds (systemWires i) {F} (J.eval i) →
        |rowMean i hk r (branchDiff i a F)| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := face_secure hl (branchCost P J)
  refine ⟨ε,hε,?_⟩
  intro i hk r a F ha hf
  have ht := h i hk r a.mask a.value _ (branch_gates i (by omega) a F P J ha hf)
  unfold faceGap at ht
  rw [row_congr i hk r _ (branchDiff i a F) (branch_law i (by omega) a F _ ha)] at ht
  exact ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
