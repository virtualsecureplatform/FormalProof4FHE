import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBranchLaw

/-! # Signed expansions of cut labels on public and private conditions -/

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

variable {ι : Type} [Fintype ι]

def expands (R₁ : Rule k) (a : ι → CutBranch k) (c : ι → ℝ) :=
  ∀ (s : Secret k) (X : System k) (f' : (Edge k → Bool) → ℝ),
    (∑ i, c i * (if CutBranch.active k (a i) s X then f' (branchRule k (a i) s X) else 0)) =
      f' (R₁ s X)

theorem uniform_expansion (R₁ : Rule k) (a : ι → CutBranch k) (c : ι → ℝ)
    (h : expands k R₁ a c) (s : Secret k) (F : System k → Bool) :
    (∑ i, c i * (if face k (a i).mask (a i).value s then
        uniformMean k (guarded k (a i) F) else 0)) = uniformMean k F := by
  have he (i : ι) : c i * (if face k (a i).mask (a i).value s then
        uniformMean k (guarded k (a i) F) else 0) =
      𝔼 X, c i * (if CutBranch.active k (a i) s X then outputValue k F X else 0) := by
    by_cases ha : face k (a i).mask (a i).value s
    · change c i * (if _ then (𝔼 X, outputValue k (guarded k (a i) F) X) else 0) = _
      simp only [ha,ite_true,Finset.mul_expect,guarded_value,CutBranch.active,true_and]
    simp [CutBranch.active,ha]
  simp_rw [he]
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_congr rfl (fun X _ ↦ h s X (fun _ ↦ outputValue k F X))

theorem expand_diff (R₁ : Rule k) (a : ι → CutBranch k) (c : ι → ℝ)
    (h : expands k R₁ a c) (F : System k → Bool)
    (s : Secret k) (e : NoiseT) (C : Coefficients k) :
    (∑ i, c i * branchDiff k (a i) F s e C) =
      reward k R₁ F s e C - uniformMean k F := by
  simp only [branchDiff,mul_sub,Finset.sum_sub_distrib,uniform_expansion k R₁ a c h]
  exact congrArg (fun z ↦ z - uniformMean k F)
    (h s (plainCut k C s e) (fun v ↦ outputValue k F (cutSystem k C s e v)))

noncomputable def ruleMean (hk : 3 ≤ k) (r : Slots k) (R₁ : Rule k) (F : System k → Bool) :=
  rowMean k hk r (reward k R₁ F)

theorem expand_gap (hk : 3 ≤ k) (r : Slots k)
    (R₁ : Rule k) (a : ι → CutBranch k) (c : ι → ℝ)
    (h : expands k R₁ a c) (F : System k → Bool) :
    ruleMean k hk r R₁ F - uniformMean k F =
      ∑ i, c i * rowMean k hk r (branchDiff k (a i) F) := by
  have he : rowMean k hk r (fun s e C ↦ ∑ i, c i * branchDiff k (a i) F s e C) =
      ∑ i, c i * rowMean k hk r (branchDiff k (a i) F) := by
    simp only [rowMean,Finset.expect_sum_comm,← Finset.mul_expect,Span.sum_E,
      expectation_const_mul]
  rw [← he]
  simp only [expand_diff k R₁ a c h,ruleMean,rowMean,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,SquaredBias.expectation_sub,expectation_const]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
