import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMeanSecurity

/-! # Taking the high digits of a noiseless linear form -/

open OracleComp Matrix Filter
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
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Rounded

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "r" => radius l
local notation "B" => (radius l * radius l)
local notation "U" => ZMod (radius l * radius l)
local instance base : NeZero B := ⟨by unfold radius; positivity⟩


theorem divides (hl : 1 ≤ l) : B ∣ modulus l := by
  unfold radius modulus
  rw [← pow_add]
  apply pow_dvd_pow
  unfold scale
  nlinarith

def low (hl : 1 ≤ l) := ZMod.castHom (divides hl) U

theorem low_val (hl : 1 ≤ l) (x : R) : (low hl x).val = x.val % B := by
  have h := congrArg (low hl) (ZMod.natCast_zmod_val x)
  rw [map_natCast] at h
  rw [← h,ZMod.val_natCast]

def label (x : R) := (x + (r:R)).val / B

def boundary (x : R) :=
  (x + (r:R)).val % B < r ∨ B ≤ (x + (r:R)).val % B + r

theorem stable (hl : 1 ≤ l) (x e : R) (he : (mag e).natAbs ≤ r) (hx : ¬boundary x) :
    label (x+e) = label x := by
  let y := x + (r:R)
  let a := y.val % B
  let t := y.val / B
  have ha : r ≤ a ∧ a+r < B := by
    unfold boundary at hx
    exact ⟨le_of_not_gt (fun h ↦ hx (.inl h)),lt_of_not_ge (fun h ↦ hx (.inr h))⟩
  let z := ((a:ℤ) + mag e).toNat
  have hz : z < B := by unfold z; omega
  have heq : (z:ℤ) = (a:ℤ) + mag e := by unfold z; omega
  have hy : a + B*t = y.val := Nat.mod_add_div _ _
  have hq : B*(t+1) ≤ modulus l := by
    obtain ⟨d,hd⟩ := divides hl
    have ht : t < d := (Nat.div_lt_iff_lt_mul (NeZero.pos B)).mpr
      (by rw [mul_comm,← hd]; exact y.val_lt)
    exact hd.symm ▸ Nat.mul_le_mul_left B ht
  have hn : z + B*t < modulus l := by rw [Nat.mul_succ] at hq; omega
  have hu : (z:R) = (a:R) + e := by
    have hh := congrArg (fun v : ℤ ↦ (v:R)) heq
    simpa only [Int.cast_natCast,Int.cast_add,LatticeCrypto.centeredRepr_eq_valMinAbs,
      ZMod.coe_valMinAbs] using hh
  have hv : (↑(z + B*t : ℕ) : R) = x + e + (r:R) := by
    rw [Nat.cast_add,hu,add_right_comm,← Nat.cast_add,hy,ZMod.natCast_zmod_val]
    exact add_right_comm _ _ _
  unfold label
  rw [← hv,ZMod.val_natCast_of_lt hn,Nat.add_mul_div_left _ _ (NeZero.pos B),
    Nat.div_eq_of_lt hz,zero_add]

end Mini.Remix.Roll.Wet.Public.Rounded

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
