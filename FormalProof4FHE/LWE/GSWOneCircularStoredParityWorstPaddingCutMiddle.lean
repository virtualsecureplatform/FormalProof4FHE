import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutEvenLayer

/-! # One predetermined even degree near the middle -/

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

def middleEven := 2*(N/4)

theorem layer_count_lower (j : ℕ) : Nat.choose N j ≤ (modeLayer k j).card := by
  let A := (Finset.univ : Finset (Fin N)).powersetCard j
  let φ : Finset (Fin N) → Secret k := fun a i ↦ decide (i ∈ a)
  have hc : A.card = Nat.choose N j := by simp [A]
  rw [← hc]
  apply Finset.card_le_card_of_injOn φ
  · intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [← (Finset.mem_powersetCard.mp ha).2]
    simp [modeDegree,φ]
  intro a _ b _ h
  ext i
  simpa [φ] using congrFun h i

theorem middle_range (hk : 3 ≤ k) :
    0 < middleEven k ∧ 2*middleEven k ≤ N ∧ N ≤ 2*middleEven k + 2 := by
  unfold middleEven
  change 0 < 2*(2*(k+1)^5*1/4) ∧ 2*(2*(2*(k+1)^5*1/4)) ≤ 2*(k+1)^5*1 ∧
    2*(k+1)^5*1 ≤ 2*(2*(2*(k+1)^5*1/4)) + 2
  have := Nat.pow_le_pow_left (by omega : 4 ≤ k+1) 5
  omega

theorem middle_count (hk : 3 ≤ k) :
    2^N ≤ 4*(N+1)*(modeLayer k (middleEven k)).card := by
  obtain ⟨_,hl,hu⟩ := middle_range k hk
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (middleEven k)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans ?_
  rw [pow_add,pow_mul,Nat.mul_comm _ (2^2),Nat.mul_assoc 4]
  apply Nat.mul_le_mul_left
  refine h.trans (Nat.mul_le_mul (Nat.succ_le_succ hl) ?_)
  exact (Nat.choose_le_choose _ hl).trans (layer_count_lower k _)

theorem middle_lower (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool)
    (hb : 4*narrowPrecision k < D) (hf : soundTest k F (narrowPrecision k))
    (hr : cutRisk k F (narrowPrecision k) ≤ 1/4) :
    1 ≤ 4*((N:ℝ)+1)*layerSum k hk r F (middleEven k) := by
  have hh := even_layer_lower k hk r F hb hf hr (middleEven k)
    (even_two_mul _) (middle_range k hk).1
  have hc : (2:ℝ)^N ≤ 4*((N:ℝ)+1)*((modeLayer k (middleEven k)).card : ℝ) := by
    exact_mod_cast middle_count k hk
  have ht := hc.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^N)
  linarith only [ht]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
