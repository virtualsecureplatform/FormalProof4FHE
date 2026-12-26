import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import FormalProof4FHE.LWE.GSWOneCircularParityGridCost

/-! # Grid dimensions for the native GSW key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeBalance (sign sign_sq sign_xor walk)
open NativeShort (ratio)
open Parity (combine flipBy)

/-! ## The largest grid side fitting the native key -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open PrecisionGates (twoWidths)

variable (k : ℕ)
local notation "N" => dimension k
local notation "t" => Nat.nthRoot 16 k
variable {r : ℕ}

def free (k r : ℕ) := Nat.nthRoot r (dimension k) - 1

theorem side (hr : r ≠ 0) : free k r + 1 = Nat.nthRoot r N := by
  unfold free
  apply Nat.sub_add_cancel
  rw [Nat.le_nthRoot_iff hr,one_pow,size_eq]
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem filled (hr : r ≠ 0) : (free k r+1)^r ≤ N := by
  rw [side k hr]
  exact Nat.pow_nthRoot_le_iff.mpr (Or.inl hr)

theorem covered (hr : r ≠ 0) : N < (free k r+2)^r := by
  rw [show free k r + 2 = free k r + 1 + 1 from rfl,side k hr]
  exact Nat.lt_pow_nthRoot_add_one hr _

abbrev Place (k a : ℕ) := Layout (dimension k) (free k (a+2)) (a+2)

theorem places (a : ℕ) : Nonempty (Place k a) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option]
    using filled k (show a+2 ≠ 0 by omega)

noncomputable def place (k a : ℕ) : Place k a := Classical.choice (places k a)

theorem root_low : t^16 ≤ k := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))

theorem root_high : k+1 ≤ (t+1)^16 := Nat.lt_pow_nthRoot_add_one (by decide) k

theorem root_floor : ∀ᶠ i in atTop, 10000*2^25 ≤ Nat.nthRoot 16 i := by
  filter_upwards [eventually_ge_atTop ((10000*2^25)^16)] with i hi
  exact (Nat.le_nthRoot_iff (by decide : (16:ℕ) ≠ 0)).mpr hi

theorem index_bound (hk : 9 ≤ k) : atRoot k + 1 ≤ 3*(t+1)^8 := by
  by_contra! h
  apply (not_le_of_gt (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)))
  refine (PrecisionGates.at_root k hk).trans ?_
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left 9 (root_high k)

end

/-! ## Grid sizes for cubic and twice-width binary LWE -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
open PrecisionGates (twoWidths)

variable (k : ℕ)
local notation "t" => Nat.nthRoot 16 k
variable {r : ℕ}

open Real (log)

theorem log_size (hr : r ≠ 0) (hu : r ≤ 4) :
    (r:ℝ) + log ((free k r + 1:ℝ)^r) ≤ 86*((t:ℝ)+1) := by
  have he : (free k r + 1:ℝ)^r ≤ 2*(((t:ℝ)+1)^16)^5 := by
    exact_mod_cast (filled k hr).trans (by
      rw [size_eq]
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (root_high k) 5))
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hl
  have h₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < (t:ℝ)+1 by positivity)
  norm_num at hl ⊢
  linarith [(show (r:ℝ) ≤ 4 by exact_mod_cast hu),Nat.cast_nonneg (α := ℝ) t]

theorem accommodate (hk : 10000*2^25 ≤ t) (hr : r ≠ 0) (hu : r ≤ 4)
    {D p : ℕ} (hp : p ≤ 24) (he : (p+2)*r ≤ 80) (hd : D ≤ 27*(t+1)^p) :
    Room (free k r) r D := by
  have ht : 1 ≤ t := by omega
  have h₁ : 4*D*(86*(t+1)) ≤ 10000*(t+1)^(p+1) := by
    calc
      _ ≤ 4*(27*(t+1)^p)*(86*(t+1)) := by gcongr
      _ = 9288*(t+1)^(p+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have h₂ : 10000*(t+1)^(p+1) ≤ t^(p+2) := by
    calc
      _ ≤ 10000*(2*t)^(p+1) := by gcongr; omega
      _ = (10000*2^(p+1))*t^(p+1) := by rw [mul_pow,mul_assoc]
      _ ≤ t*t^(p+1) := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : p+1 ≤ 25))).trans hk)
      _ = _ := (pow_succ' _ _).symm
  have h₃ : t^(p+2) ≤ free k r + 1 := by
    rw [side k hr,Nat.le_nthRoot_iff hr,← pow_mul,size_eq]
    calc
      _ ≤ t^80 := Nat.pow_le_pow_right ht he
      _ = (t^16)^5 := (pow_mul _ 16 5)
      _ ≤ (k+1)^5 := Nat.pow_le_pow_left ((root_low k).trans (Nat.le_succ k)) 5
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  unfold Room
  refine (mul_le_mul_of_nonneg_left (log_size k hr hu)
    (show (0:ℝ) ≤ 4*D by positivity)).trans ?_
  exact_mod_cast h₁.trans (h₂.trans h₃)

theorem cubic_room : ∀ᶠ i in atTop, Room (free i 3) 3 (cubic (atRoot i)) := by
  filter_upwards [root_floor,eventually_ge_atTop 9] with i hi hk
  apply accommodate i hi (by decide) (by decide) (p := 24) (by decide) (by decide)
  unfold cubic
  apply (Nat.pow_le_pow_left (index_bound i hk) 3).trans
  rw [mul_pow,← pow_mul]
  exact le_rfl

theorem twoWidths_room :
    ∀ᶠ i in atTop, Room (free i 4) 4 (twoWidths (atRoot i)) := by
  filter_upwards [root_floor,eventually_ge_atTop 9] with i hi hk
  apply accommodate i hi (by decide) (by decide) (p := 16) (by decide) (by decide)
  unfold twoWidths
  refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (index_bound i hk) 2)).trans ?_
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

end

end FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
