import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSyndromeList

/-! # Statistical inversion for every sampler passing the invertibility test -/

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

variable {Ω : Type} [Fintype Ω] (P : ProbComp Ω) (A : Ω → Matrix (Edge k) (Fin (dimension k)) (ZMod (radixSize k * radixSize k)))
  (U : Ω → Matrix (Edge k) (Edge k) (ZMod (radixSize k * radixSize k))) (x : Ω → ErrorInput k)

noncomputable def exactRate (G : Inverter k) :=
  expectation P fun t ↦ exactHit k G (A t) (U t) (x t)

theorem average_choice {n : ℕ} (hn : 0 < n) (f : Ω → ℝ) (v : Fin n → Ω → ℝ)
    (h : ∀ t ∈ support P, f t ≤ ∑ j, v j t) :
    ∃ j, expectation P f ≤ (n:ℝ) * expectation P (v j) := by
  let r := fun i ↦ expectation P (v i)
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  refine ⟨j,le_trans (b := ∑ i, r i) ?_ ?_⟩
  · simp only [r,expectation]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : t ∈ support P
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h t ht) ENNReal.toReal_nonneg
    simp [probOutput_eq_zero_of_not_mem_support ht]
  exact (Finset.sum_le_sum hj).trans (by simp [r])

theorem statistical_inversion (b : ℕ) (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (hx : ∀ t ∈ support P, admissible k b (x t)) :
    ∃ G : Inverter k, expectation P (unitTest k ∘ U) ≤
      (cap k:ℝ) * exactRate k P A U x G := by
  obtain ⟨j,hj⟩ := average_choice P (n := cap k) (by unfold cap; omega) (fun t ↦ unitTest k (U t))
    (fun j t ↦ exactHit k (selectOption k b j) (A t) (U t) (x t))
    (fun t ht ↦ sum_hits k b hc (A t) (U t) (x t) (hx t ht))
  refine ⟨selectOption k b j,?_⟩
  simp only [Function.comp_def,exactRate]
  exact hj

theorem statistical_tradeoff (hk : 1 ≤ k) (b : ℕ)
    (hc : ∀ X : System k, (solutions k X b).card < cap k)
    (hx : ∀ t ∈ support P, admissible k b (x t)) :
    ∃ G : Inverter k, 1 ≤ ((E₀:ℝ)+1) * (unitGap k P U +
      (cap k:ℝ) * exactRate k P A U x G) := by
  obtain ⟨G,hG⟩ := statistical_inversion k P A U x b hc hx
  refine ⟨G,(units_lower k hk).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl hG)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
