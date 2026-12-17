import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCarryCompile

/-! # Bounding simultaneous noisy product equations with low mask relations -/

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

local notation "draw" => Pair.instanceDraw N M (narrow k)

def explained (hk : 1 ≤ k) (H : Builder k) (C : Mixer k) (b m : ℕ) (X : Batch k) :=
  marginFits k (H X) (C X) b ∧ imageCount k hk (C X) ≤ m

noncomputable def explainedRate (hk : 1 ≤ k) (H : Builder k) (C : Mixer k) (b m : ℕ) :=
  expectation draw (fun x ↦ if consistent k x.1 (H x.2) b ∧ explained k hk H C b m x.2
    then (1:ℝ) else 0)

theorem guess_cost {I J : Type} [AddCommGroup I] [AddCommGroup J] [Fintype I] [Fintype J]
    (u : I →+ J) (v : I) (m : ℕ) (hm : rangeSize u ≤ m)
    (p : I → Prop) [DecidablePred p] (h : ∀ d, u v = u d → p d) :
    1 ≤ (m:ℝ) * (𝔼 d, if p d then (1:ℝ) else 0) := by
  unfold rangeSize at hm
  refine (guess_image u v).symm.le.trans ?_
  refine mul_le_mul (Nat.cast_le.mpr hm) (Finset.expect_le_expect ?_)
    (Finset.expect_nonneg (by intro d _; split <;> norm_num)) (Nat.cast_nonneg _)
  intro d _
  split
  · next hd => rw [ite_eq_left (h d hd)]
  split <;> norm_num

theorem explained_point (hk : 1 ≤ k) (H : Builder k) (C : Mixer k) (b m : ℕ)
    (x : Secret k × Batch k) :
    (if consistent k x.1 (H x.2) b ∧ explained k hk H C b m x.2 then (1:ℝ) else 0) ≤
      m * expectation ($ᵗ Labels k) (fun d ↦ if matchesParity k hk (mixProposal k H C d) x
        then (1:ℝ) else 0) := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  split
  · next h =>
    obtain ⟨hx,ht,hm⟩ := h
    let u := parityImage k hk (C x.2)
    exact guess_cost u (productBit k x.1) m hm (fun d ↦ matchesParity k hk (mixProposal k H C d) x)
      (fun d hd ↦ parity_of_mix k hk x.1 (H x.2) (C x.2) d b hx ht hd)
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.expect_nonneg (by intro d _; split <;> norm_num))

theorem pull_constant {I : Type} [Fintype I] (P : ProbComp I) (c : ℝ) (f : I → ℝ) :
    expectation P (fun i ↦ c * f i) = c * expectation P f := by
  simp only [expectation,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)

theorem explained_bound (hk : 1 ≤ k) (H : Builder k) (C : Mixer k) (b m : ℕ)
    (δ : ℝ) (h : ∀ d, parityRate k hk (mixProposal k H C d) ≤ δ) :
    explainedRate k hk H C b m ≤ m * δ := by
  refine (Span.mono_E draw (explained_point k hk H C b m)).trans ?_
  rw [pull_constant,interchange]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Span.mono_E ($ᵗ Labels k) h).trans (expectation_const _ _).le

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
