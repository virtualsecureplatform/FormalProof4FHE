import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingHighGates

/-! # Two digits for noisy products -/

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

def lower := ZMod.castHom (dvd_mul_right D D) Z
def upperDigit (x : T) : Z := ↑(x.val / D)

def embedDigit : Z →+ T where
  toFun z := ↑(D * z.val)
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add,← Nat.mul_mod_mul_left _ _ _,ZMod.natCast_mod,Nat.mul_add,Nat.cast_add]

theorem embed_val (x : Z) : (embedDigit k x).val = D * x.val := by
  exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos D))

theorem embed_norm (x : Z) : (mag (embedDigit k x)).natAbs = D * (mag x).natAbs := by
  simp only [LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.valMinAbs_natAbs_eq_min,embed_val]
  rw [← Nat.mul_min_mul_left,Nat.mul_sub]

theorem embed_upper (x : T) :
    embedDigit k (upperDigit k x) = x - ↑(x.val % D) := by
  have h := congrArg (Nat.cast : ℕ → T) (Nat.mod_add_div x.val D)
  rw [Nat.cast_add,ZMod.natCast_zmod_val] at h
  change (↑(D * (upperDigit k x).val) : T) = _
  rw [upperDigit,ZMod.val_natCast,← Nat.mul_mod_mul_left _ _ _,ZMod.natCast_mod]
  exact (sub_eq_iff_eq_add'.mpr h.symm).symm

theorem lower_embed (x : Z) : lower k (embedDigit k x) = 0 := by
  change lower k (↑(D * x.val)) = _
  rw [map_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul]

theorem lower_norm (x : T) : (mag (lower k x)).natAbs ≤ (mag x).natAbs := by
  have h : ((mag x : ℤ) : Z) = lower k x := by
    rw [← map_intCast (lower k),LatticeCrypto.centeredRepr_eq_valMinAbs,ZMod.coe_valMinAbs]
  rw [← h]
  exact centeredRepr_intCast_natAbs_le _

theorem embed_mul (u v : Z) :
    embedDigit k (u * v) = (u.val:T) * embedDigit k v := by
  change (↑(D * (u*v).val) : T) = (u.val:T) * ↑(D * v.val)
  rw [ZMod.val_mul,← Nat.mul_mod_mul_left _ _ _,ZMod.natCast_mod]
  push_cast
  ring

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
