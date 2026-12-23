import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingUnitFamily

/-! # Binary cut labels and an affine change of masks -/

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

def cutBits (s : Secret k) (j : Edge k) : Bool := xor (s j.val.1) (s j.val.2)

def halfDigit : T := ↑(D / 2)

def incident (j : Edge k) (i : Fin N) : T :=
  (if i = j.val.1 then halfDigit k else 0) + (if i = j.val.2 then halfDigit k else 0)

theorem twice_half (hk : 1 ≤ k) :
    halfDigit k + halfDigit k = embedDigit k 1 := by
  have hd : 2 ∣ D := by
    rw [Disclosure.Selective.Counts.radix_size k hk]
    exact dvd_pow_self _ (by unfold scale; omega)
  have hn : 1 < D := by
    rw [Disclosure.Selective.Counts.radix_size k hk]
    exact one_lt_pow₀ (by decide) (by unfold scale; omega)
  have : Fact (1 < D) := ⟨hn⟩
  change (↑(D / 2) : T) + ↑(D / 2) = ↑(D * (1 : Z).val)
  rw [← Nat.cast_add,ZMod.val_one,mul_one,← two_mul,Nat.mul_div_cancel' hd]

theorem cut_identity (hk : 1 ≤ k) (s : Secret k) (j : Edge k) :
    dotProduct (binaryEmbed s) (incident k j) =
      embedDigit k (productBit k s j) + (if cutBits k s j then halfDigit k else 0) := by
  simp only [incident,dotProduct,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  cases h : s j.val.1 <;> cases h' : s j.val.2 <;>
    simp [productBit,binaryEmbed,cutBits,h,h',twice_half k hk]

theorem half_separated (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D) :
    2*b < (mag (halfDigit k)).natAbs := by
  have ht := centeredRepr_add_natAbs_le (halfDigit k) (halfDigit k)
  rw [twice_half k hk,digit_separation k hk] at ht
  omega

def clearOutside (p : Picks k) (X : System k) : System k :=
  fun j ↦ if j ∈ Set.range p then X j else 0

theorem cleared_projection (p : Picks k) (X : System k) :
    projection k p (clearOutside k p X) = projection k p X := by
  funext a i
  change lower k ((clearOutside k p X (p a)).1 i) = _
  rw [clearOutside,ite_eq_left (Set.mem_range_self a)]
  rfl

theorem cleared_fits (p : Picks k) (X : System k) (s : Secret k) (b : ℕ)
    (h : ∀ a, (mag (residual k s (productBit k s (p a)) (X (p a)))).natAbs ≤ b) :
    fitsLow k s (clearOutside k p X) b := by
  intro j
  rw [clearOutside]
  split
  · next hj =>
      obtain ⟨a,rfl⟩ := hj
      refine ⟨_,h a,?_⟩
      simp only [offsetBody,residual,add_sub_cancel]
  refine ⟨0,?_,?_⟩
  · simp [LatticeCrypto.centeredRepr_eq_valMinAbs]
  simp [offsetBody,lower_embed]

theorem selected_unique (g : System k → Secret k) (p : Picks k) (b : ℕ)
    (X : System k) (h : universalAt k g p b (projection k p X))
    (s t : Secret k)
    (hs : ∀ a, (mag (residual k s (productBit k s (p a)) (X (p a)))).natAbs ≤ b)
    (ht : consistent k t X b) : t = s := by
  apply low_unique k g p b (clearOutside k p X) _ _ _
    (cleared_fits k p X t b (fun a ↦ ht (p a))) (cleared_fits k p X s b hs)
  rwa [cleared_projection]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
