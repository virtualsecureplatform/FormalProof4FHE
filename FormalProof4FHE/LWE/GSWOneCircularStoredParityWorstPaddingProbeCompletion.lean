import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingProbeGraph

/-! # Public verification of arbitrary high digit completions -/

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

def agreesLow (X Y₀ : System k) : Prop :=
  ∀ j, (∀ i, lower k ((X j).1 i) = lower k ((Y₀ j).1 i)) ∧
    lower k (X j).2 = lower k (Y₀ j).2

theorem difference_high (x y : T) (h : lower k x = lower k y) :
    x + embedDigit k (upperDigit k (y-x)) = y := by
  have he : lower k (y-x) = 0 := by rw [map_sub,h,sub_self]
  have hz : (y-x).val % D = 0 := by
    have ht : lower k (y-x) = (↑(y-x).val : Z) :=
      (congrArg (lower k) (ZMod.natCast_zmod_val _)).symm.trans (map_natCast _ _)
    rw [ht] at he
    simpa only [ZMod.val_natCast,ZMod.val_zero] using congrArg ZMod.val he
  rw [embed_upper,hz,Nat.cast_zero,sub_zero,add_sub_cancel]

theorem agrees_iff (X Y₀ : System k) :
    agreesLow k X Y₀ ↔ ∃ U v, Y₀ = completeHigh k X U v := by
  constructor
  · intro h
    refine ⟨fun j i ↦ upperDigit k ((Y₀ j).1 i - (X j).1 i),
      fun j ↦ upperDigit k ((Y₀ j).2 - (X j).2),?_⟩
    funext j
    exact Prod.ext (funext fun i ↦ (difference_high k _ _ ((h j).1 i)).symm)
      (difference_high k _ _ (h j).2).symm
  rintro ⟨U,v,rfl⟩ j
  simp [completeHigh,map_add,lower_embed]

theorem unlabelled_form (hk : 3 ≤ k) (slot : Slots k) (s : Secret k) (A : Pad k) (e : Body k) :
    unlabelled k hk slot (A,binaryEmbed s ᵥ* A + e) =
    labelled k (selected k hk slot A) s (fun j ↦ trim k hk (e (slot j))) 0 := by
  funext j
  refine Prod.ext rfl ?_
  simp only [unlabelled,sample_phase,labelled,Pi.zero_apply,map_zero,add_zero]
  rfl

noncomputable def completionRate (hk : 3 ≤ k) (slot : Slots k) (F : System k → Bool)
    (H : Builder k) :=
  expectation (Pair.instanceDraw N M (narrow k)) (fun x ↦
    if agreesLow k (unlabelled k hk slot x.2) (H x.2) ∧ F (H x.2) = true then (1:ℝ) else 0)

theorem completion_bound (hk : 3 ≤ k) (slot : Slots k) (F : System k → Bool)
    (j : Edge k) (H : Builder k) (p : Picks k) :
    completionRate k hk slot F H ≤
      predicted k hk slot F j (readBits k F j ∘ H) + recognitionRisk k F p (narrowPrecision k) := by
  rw [← probe_mean k hk slot F,predicted,completionRate,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  rintro ⟨s,X⟩ _
  by_cases h : (s,X) ∈ support (Pair.instanceDraw N M (narrow k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [Pair.instanceDraw,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff,Prod.mk.injEq] at h
    obtain ⟨s₁,_,A,_,e,hx,rfl,rfl⟩ := h
    simp only [probeCharge,Function.comp_apply]
    by_cases hg : recognizes k F p (narrowPrecision k) (restrictMasks k p (selected k hk slot A))
    · have he : ∀ t : Edge k, (mag (trim k hk (e (slot t)))).natAbs ≤ narrowPrecision k := by
        intro t
        exact (trim_norm k hk _).trans (narrow_support_bound k _
          (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (slot t)))
      rw [ite_eq_left hg,add_zero,translated_form,read_correct k (by omega) F p _ _ hg s _ he j]
      split
      · next hy =>
          obtain ⟨hl,ha⟩ := hy
          rw [unlabelled_form,agrees_iff] at hl
          obtain ⟨U,v,hu⟩ := hl
          rw [hu] at ha
          have ht := (congrArg (readBits k F j) hu).trans
            (graph_extract k (by omega) F p _ _ hg s _ he U v ha j)
          rw [ite_eq_left ht]
      split <;> norm_num
    rw [ite_eq_right hg]
    split <;> split <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
