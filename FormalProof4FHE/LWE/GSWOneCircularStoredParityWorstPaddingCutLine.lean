import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShare

/-! # Translating the native masks along a secret linear statistic -/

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

private theorem right_action {α : Type} [AddGroup α] (x y : α) :
    Equiv.addRight x y = y + x := rfl

def lineRows (u : VectorT) (g : T) (y : NoiseT) (v : Edge k → Bool) : System k :=
  fun j ↦ (y j • u, g * y j - (if v j then halfDigit k else 0))

theorem line_fixed (u : VectorT) (g : T) (y : NoiseT) (v : Edge k → Bool)
    (s : Secret k) (e : NoiseT) (F : System k → ℝ) :
    (𝔼 C, F (addRows k (lineRows k u g y v) (plainCut k C s e))) =
      𝔼 C, F (cutSystem k C s
        (fun j ↦ e j + (g - dotProduct (binaryEmbed s) u) * y j) v) := by
  refine Fintype.expect_equiv (Equiv.addRight (fun j ↦ y j • u : Coefficients k)) _ _ fun C ↦ ?_
  apply congrArg F
  funext j
  simp only [addRows,lineRows,plainCut,cutSystem,right_action,Pi.add_apply,
    Bool.false_eq_true,ite_false,sub_zero,dotProduct_add,dotProduct_smul,smul_eq_mul]
  apply Prod.ext
  · dsimp; abel
  · dsimp; ring

theorem line_cancel (u : VectorT) (g : T) (v : Edge k → Bool)
    (s : Secret k) (e : NoiseT) (F : System k → ℝ)
    (hd : g - dotProduct (binaryEmbed s) u ∣ halfDigit k) :
    (𝔼 y : NoiseT, 𝔼 C, F (addRows k (lineRows k u g y v) (plainCut k C s e))) =
      𝔼 y : NoiseT, 𝔼 C, F (addRows k (lineRows k u g y (fun _ ↦ false)) (plainCut k C s e)) := by
  obtain ⟨c,hc⟩ := hd
  simp only [line_fixed]
  refine Fintype.expect_equiv (Equiv.addRight (fun j ↦ if v j then -c else 0 : NoiseT))
    _ _ fun y ↦ ?_
  apply Finset.expect_congr rfl
  intro C _
  apply congrArg F
  funext j
  simp only [cutSystem,right_action,Pi.add_apply,Bool.false_eq_true,ite_false,sub_zero]
  cases v j <;> simp [hc]
  ring

theorem half_power (hk : 1 ≤ k) : halfDigit k = (2:T)^(2*scale k-1) := by
  unfold halfDigit
  have hp : radixSize k / 2 = 2^(2*scale k-1) := by
    rw [Disclosure.Selective.Counts.radix_size k hk]
    have he : 2^(2*scale k) = 2^(2*scale k-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by unfold scale; omega)]
    rw [he,Nat.mul_div_cancel _ (by decide)]
  rw [hp,Nat.cast_pow,Nat.cast_ofNat]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
