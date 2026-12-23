import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUniform

/-! # Reversible changes conditioned on public masks, low bits and earlier rows -/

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

abbrev Schedule := System k → Edge k → Bool

def shiftRows (L : Schedule k) (X : System k) : System k :=
  fun j ↦ ((X j).1,(X j).2 - (if L X j then halfDigit k else 0))

def sharedLow (X Y₁ : System k) :=
  (∀ j, (X j).1 = (Y₁ j).1) ∧
    ∀ j, lower k ((X j).2 + (X j).2) = lower k ((Y₁ j).2 + (Y₁ j).2)

/-- Each input may choose its own order. Agreement on the low data and all
earlier bodies must force the same choice at the current row. -/
def ordered (L : Schedule k) :=
  ∀ X, ∃ rank : Edge k → ℕ, ∀ j Y₁, sharedLow k X Y₁ →
    (∀ i, rank i < rank j → (X i).2 = (Y₁ i).2) → L X j = L Y₁ j

theorem shift_low (hk : 1 ≤ k) (L : Schedule k) (X : System k) :
    sharedLow k (shiftRows k L X) X := by
  refine ⟨fun _ ↦ rfl,?_⟩
  intro j
  simp only [shiftRows]
  split
  · rw [show ∀ a b : T, a-b+(a-b) = (a+a)-(b+b) from by intros; abel,
      twice_half k hk,map_sub,lower_embed,sub_zero]
  simp

theorem shift_injective (hk : 1 ≤ k) (L : Schedule k) (hl : ordered k L) :
    Function.Injective (shiftRows k L) := by
  intro X Y₁ h
  have hs : sharedLow k X Y₁ := by
    have hx := shift_low k hk L X
    rw [h] at hx
    have hy := shift_low k hk L Y₁
    exact ⟨fun j ↦ (hx.1 j).symm.trans (hy.1 j),fun j ↦ (hx.2 j).symm.trans (hy.2 j)⟩
  obtain ⟨rank,hr⟩ := hl X
  have he (n : ℕ) (j : Edge k) (hj : rank j < n) : (X j).2 = (Y₁ j).2 := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      have ht := hr j Y₁ hs (fun i hi' ↦ ih i (by omega))
      have hw := congrArg Prod.snd (congrFun h j)
      simp only [shiftRows,ht,sub_left_inj] at hw
      exact hw
  funext j
  exact Prod.ext (hs.1 j) (he _ j (Nat.lt_succ_self _))

theorem shift_uniform (hk : 1 ≤ k) (L : Schedule k) (hl : ordered k L)
    (F : System k → Bool) : uniformMean k (F ∘ shiftRows k L) = uniformMean k F := by
  let σ := Equiv.ofBijective (shiftRows k L) ⟨shift_injective k hk L hl,
    Finite.surjective_of_injective (shift_injective k hk L hl)⟩
  exact Fintype.expect_equiv σ _ _ (fun _ ↦ rfl)

theorem shifted_native (hk : 3 ≤ k) (r : Slots k) (L : Schedule k)
    (s : Secret k) (A : Pad k) (e : Body k) :
    let X := baseRows k hk r (A,binaryEmbed s ᵥ* A + e)
    shiftRows k L X = cutSystem k (selected k hk r A) s
      (fun j ↦ trim k hk (e (r j))) (L X) := by
  dsimp only
  rw [← inject_native]
  funext j
  simp [shiftRows,baseRows,injectCut]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
