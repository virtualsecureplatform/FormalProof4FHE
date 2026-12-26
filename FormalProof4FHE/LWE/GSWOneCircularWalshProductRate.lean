import FormalProof4FHE.LWE.GSWOneCircularWalshProductOffset

/-! # A vanishing fraction of coordinates suffices -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open LeftoverHash (binarySubsetSum)

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width Small Hard Mixture)
open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => NativeAux.bits k
local notation "y" => k.sqrt + 1

structure Ready (r b h : ℕ) : Prop where
  positive : 0 < b
  moment : (16*b)^2 ≤ 2^h
  sample : N ≤ b*r
  count : (g+k)*2^(h+1) ≤ r
  offset : NativeCube.Enough k h

def reserve (i : ℕ) := 600 * (i.sqrt + 1)^9
def portion (i : ℕ) := (i.sqrt + 1)/128
def height (i : ℕ) := (Nat.log 2 (i.sqrt + 1) - 2)*2

theorem height_bounds (hk : 4 ≤ y) :
    (16*portion k)^2 ≤ 2^height k ∧ 16*2^height k ≤ y^2 := by
  let a := Nat.log 2 y - 2
  have ha : 2 ≤ Nat.log 2 y := Nat.le_log_of_pow_le (by decide) hk
  have he : Nat.log 2 y = a+2 := (Nat.sub_add_cancel ha).symm
  have hl := Nat.pow_log_le_self 2 (show y ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  rw [he,pow_add] at hl
  rw [he,pow_succ,pow_add] at hu
  change _ ≤ (2:ℕ)^(a*2) ∧ 16*2^(a*2) ≤ _
  rw [pow_mul]
  constructor
  · exact Nat.pow_le_pow_left (by unfold portion; omega) _
  rw [show (16:ℕ) = 4^2 by decide,← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

theorem projection_le : g + k ≤ 4375 * y^7 := by
  have hh : atRoot k + 1 ≤ 3 * y := by unfold atRoot; omega
  have hc : k ≤ y^7 := (Nat.lt_succ_sqrt' k).le.trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  rw [NativeAux.bits,width,scale,dim_formula]
  calc
    _ ≤ (3*y)^2 * (2*(3*y)^5) + y^7 := by gcongr
    _ = _ := by ring

theorem fits (hk : 256 ≤ y) : Ready k (reserve k) (portion k) (height k) := by
  have ⟨hl,hu⟩ := height_bounds k (by omega)
  refine ⟨by unfold portion; omega,hl,?_,?_,?_⟩
  · have hh : y ≤ 256 * portion k := by unfold portion; omega
    rw [dim_formula,reserve]
    calc
      _ ≤ 2 * (y^2)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' k) _)
      _ = 2 * y * y^9 := by ring
      _ ≤ 2 * (256 * portion k) * y^9 := by gcongr
      _ ≤ _ := by rw [← mul_assoc,← mul_assoc,mul_comm (portion k)]; gcongr; norm_num
  · rw [reserve,pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16)
    calc
      _ = (g+k) * (16*2^height k) * 2 := by ring
      _ ≤ (4375 * y^7) * y^2 * 2 := by gcongr; exact projection_le k
      _ = 8750 * y^9 := by ring
      _ ≤ _ := by rw [← mul_assoc 16 600]; gcongr; norm_num
  · rw [NativeCube.Enough,narrowPrecision,scale]
    have he : y^2 ≤ (atRoot k+1)^2 := Nat.pow_le_pow_left (by unfold atRoot; omega) _
    have hp : 0 < 2^height k := by positivity
    refine le_trans (by omega : 2^height k + 1 ≤ (atRoot k+1)^2)
      (Nat.pow_le_pow_right (by omega) (by decide))

theorem ready : ∀ᶠ i in atTop, Ready i (reserve i) (portion i) (height i) := by
  filter_upwards [eventually_ge_atTop (256*256)] with i hi
  exact fits i ((Nat.le_sqrt.mpr hi).trans (Nat.le_succ _))

theorem vanishing (a : ℕ) : ∀ᶠ i in atTop, a * reserve i ≤ dimension i := by
  let c := 600 * 4^5 * a
  filter_upwards [eventually_ge_atTop (c*c)] with i hi
  let u := i.sqrt + 1
  have hu : c ≤ u := (Nat.le_sqrt.mpr hi).trans (Nat.le_succ _)
  have he : u^2 ≤ 4*(i+1) := by
    unfold u
    nlinarith [Nat.sqrt_le i,Nat.sqrt_le_self i]
  rw [dim_formula,reserve]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4^5)
  calc
    _ = c*u^9 := by unfold c u; ring
    _ ≤ u*u^9 := Nat.mul_le_mul_right _ hu
    _ = (u^2)^5 := by ring
    _ ≤ (4*(i+1))^5 := Nat.pow_le_pow_left he _
    _ ≤ _ := by rw [mul_pow,mul_left_comm (4^5) 2]; omega

theorem exponent (x : HelperEntropy.Image k) : (2^width (atRoot k) : ℕ) • x = 0 := by
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,← show modulus (atRoot k) = 2^width (atRoot k) by
    unfold modulus; rfl,ZMod.natCast_self,zero_mul,Pi.zero_apply]

theorem compare {r b h : ℕ} (hr : Ready k r b h)
    (J : (Fin N → HelperEntropy.Image k) → HelperEntropy.Image k → Bits N → ℝ)
    (hf : ∀ T z s, |J T z s| ≤ 1) (hi : ∀ T z, Omits r (J T z)) :
    |(𝔼 s, NativeBias.correlated (NativeCube.lowBits k h) J s) -
      𝔼 s, NativeBias.independentMean J s| ≤ (1/2:ℝ)^k := by
  refine (omitted _ (NativeCube.representative k h) (exponent k) J
    hr.moment hr.positive hr.sample hr.count hf hi).trans_eq ?_
  rw [NativeAux.image_card,Nat.cast_pow,Nat.cast_ofNat,pow_add,← mul_assoc,← mul_pow]
  norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProduct
