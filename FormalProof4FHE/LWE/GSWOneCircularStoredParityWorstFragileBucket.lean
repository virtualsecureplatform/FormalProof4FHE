import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileFixedList

/-! # A common carry-free offset for every hidden pair -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "D" => depth k
local notation "Out" => Bits (N - D)
variable (E : LayoutAt depth k)
local notation "joinE" => Restriction.join E Bool

local notation "read" => unpack g PP
local notation "W" => width k
local notation "Pair" => Triangle.Index (depth k)
local notation "Z" => Orbit.Pivots (modulus k) (depth k)
local notation "spread" => Orbit.spread E g PP
local notation "extract" => Orbit.extract E g PP (Orbit.levels k)

def dropped := Nat.log 2 ((depth k)^2) + 1
def radix := 2 ^ dropped k
abbrev Offset := Fin ((depth k)^2 + 1)
def lowPart (x : R) : R := ↑(x.val % radix k)

theorem radix_large : D^2 < radix k := Nat.lt_pow_succ_log_self Nat.one_lt_two _

theorem modular_add (hd : radix k ∣ modulus k) (x y : R) :
    (x+y).val % radix k = (x.val + y.val) % radix k := by
  rw [ZMod.val_add,Nat.mod_mod_of_dvd _ hd]

theorem low_step (x : R) (a : Offset k) (ha : (-x-1).val % radix k ≠ a.val) :
    lowPart k (x + a.val + 1) = lowPart k (x + a.val) + 1 := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  by_cases hw : W ≤ dropped k
  · have hl (z : R) : lowPart k z = z := by
      unfold lowPart
      rw [Nat.mod_eq_of_lt (z.val_lt.trans_le (show modulus k ≤ radix k by
        rw [hq]; exact Nat.pow_le_pow_right (by decide) hw)),ZMod.natCast_zmod_val]
    rw [hl,hl]
  have hd : radix k ∣ modulus k := by
    rw [hq]
    exact pow_dvd_pow 2 (le_of_not_ge hw)
  have hl : a.val < radix k := lt_of_le_of_lt (Nat.le_of_lt_succ a.isLt) (radix_large k)
  have hn : (x + (a.val : R) + 1).val % radix k ≠ 0 := by
    intro h
    apply ha
    have he := modular_add k hd (-x-1) (x + a.val + 1)
    rw [show -x-1+(x+(a.val:R)+1) = a.val by ring,ZMod.val_natCast,
      Nat.mod_mod_of_dvd _ hd,Nat.mod_eq_of_lt hl,Nat.add_mod,h,add_zero,Nat.mod_mod] at he
    exact he.symm
  have he : (x + (a.val:R) + 1).val % radix k =
      ((x + (a.val:R)).val % radix k + 1) % radix k := by
    rw [modular_add k hd,ZMod.val_one_eq_one_mod,Nat.add_mod,Nat.mod_mod_of_dvd _ hd,
      ← Nat.add_mod_mod,← Nat.add_mod_mod]
    simp [Nat.add_mod]
  have hlt := Nat.mod_lt (x + (a.val:R)).val (show 0 < radix k by unfold radix; positivity)
  have hs : (x + (a.val:R)).val % radix k + 1 < radix k := by
    by_contra h
    rw [he,show (x + (a.val:R)).val % radix k + 1 = radix k by omega,Nat.mod_self] at hn
    contradiction
  simp only [lowPart,he,Nat.mod_eq_of_lt hs,Nat.cast_add,Nat.cast_one]

def Safe (z : Z) (a : Offset k) : Prop := ∀ u, (-z u - 1).val % radix k ≠ a.val

theorem safe_exists (z : Z) : ∃ a, Safe k z a := by
  let blocked := Finset.univ.image (fun u : Pair ↦ (-z u - 1).val % radix k)
  have hh : blocked.card ≤ D^2 := Finset.card_image_le.trans (by
    rw [Finset.card_univ,Fintype.card_fin]
    exact Nat.choose_le_pow _ _)
  by_contra! h
  have hsub : Finset.range (D^2+1) ⊆ blocked := by
    intro a ha
    by_contra hn
    apply h ⟨a,Finset.mem_range.mp ha⟩
    exact fun u he ↦ hn (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,he⟩)
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
