import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutProjection

/-! # A uniform permutation within one unit of doubling -/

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

private theorem even_square (hk : 1 ≤ k) : 2 ∣ D*D := by
  apply dvd_mul_of_dvd_left
  rw [Disclosure.Selective.Counts.radix_size k hk]
  exact dvd_pow_self _ (by unfold scale; omega)

def unrollBit (x : T) : T :=
  ↑(x.val / 2 + (D*D/2) * (x.val % 2))

theorem unroll_val (x : T) :
    (unrollBit k x).val = x.val / 2 + (D*D/2) * (x.val % 2) := by
  apply ZMod.val_natCast_of_lt
  have hx := x.val_lt
  rcases (show x.val % 2 = 0 ∨ x.val % 2 = 1 by omega) with h|h
  · rw [h,mul_zero]; omega
  rw [h,mul_one]
  omega

theorem unroll_injective (hk : 1 ≤ k) : Function.Injective (unrollBit k) := by
  intro x y h
  have he := congrArg ZMod.val h
  rw [unroll_val,unroll_val] at he
  have hx := x.val_lt
  have hy := y.val_lt
  have hd := even_square k hk
  apply ZMod.val_injective
  rcases (show x.val % 2 = 0 ∨ x.val % 2 = 1 by omega) with h₁|h₁ <;>
    rcases (show y.val % 2 = 0 ∨ y.val % 2 = 1 by omega) with h₂|h₂ <;>
    simp only [h₁,h₂,mul_zero,mul_one] at he <;> omega

noncomputable def rollBit (hk : 1 ≤ k) : Equiv.Perm T :=
  (Equiv.ofBijective _ (show Function.Bijective (unrollBit k) from ⟨unroll_injective k hk,Finite.surjective_of_injective (unroll_injective k hk)⟩)).symm

theorem roll_error (hk : 1 ≤ k) (x : T) :
    (mag (rollBit k hk x - (x + x))).natAbs ≤ 1 := by
  obtain ⟨y,rfl⟩ := (rollBit k hk).symm.surjective x
  rw [Equiv.apply_symm_apply]
  change (mag (y - (unrollBit k y + unrollBit k y))).natAbs ≤ 1
  have he : y = unrollBit k y + unrollBit k y + ↑(y.val % 2) := by
    have hm : y.val / 2 + (D*D/2) * (y.val % 2) +
        (y.val / 2 + (D*D/2) * (y.val % 2)) + y.val % 2 = y.val + (D*D) * (y.val % 2) := by
      have hd := Nat.mul_div_cancel' (even_square k hk)
      rcases (show y.val % 2 = 0 ∨ y.val % 2 = 1 by omega) with h|h <;>
        simp only [h,mul_zero,mul_one] <;> omega
    unfold unrollBit
    rw [← Nat.cast_add,← Nat.cast_add,hm,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
      ZMod.natCast_zmod_val,zero_mul,add_zero]
  rw [sub_eq_iff_eq_add'.mpr he]
  exact (centeredRepr_natCast_natAbs_le _).trans (by omega)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
