import FormalProof4FHE.LWE.GSWOneCircularNativePadUniform

/-! # A noisy affine hint under a second binary key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeNoisy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativePad (field field_level mark markBatch mark_stamp message atLevel
  encode freshAt fresh_eq plain avg_prod)
open LeftoverHash (binarySubsetSum)
open NativeBias (iid_average uniform_average)
open TFHE.NoiseBounds

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Q" => ZMod (modulus k)
local notation "q" => modulus k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "lvl" => Fin Wg
local notation "b" => GSWOneCircular.weight k
local notation "Δ" => NativePad.base k
local notation "E" => narrowPrecision k
local notation "mag" => LatticeCrypto.centeredRepr

/-- The auxiliary modulus has two blocks of 2(k+1) bits. -/
def base := 2^(4*scale k)
def unit := 2^(scale k ^ 2 - 4*scale k)
def depth := min Wg (5*scale k)
def length := N * depth k

instance : NeZero (base k) := ⟨by unfold base; positivity⟩
instance : NeZero (unit k) := ⟨by unfold unit; positivity⟩

local notation "D" => base k
local notation "R" => ZMod (base k)
local notation "a" => depth k
local notation "m" => length k
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "γ" => unit k

theorem lower (hk : 6 ≤ k) : a = 5 * scale k := by
  exact min_eq_right (show 5 * (k+1) ≤ (k+1)^2 by nlinarith)

theorem capacity (hk : 6 ≤ k) : (4*scale k)*N + 2*k ≤ m := by
  rw [length,lower k hk]
  have hn : 2 ≤ N := by
    rw [dim_formula]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold scale
  nlinarith

theorem big (hk : 6 ≤ k) : D ≤ b ∧ 2^a ≤ b := by
  rw [lower k hk]
  unfold base GSWOneCircular.weight scale
  constructor <;> apply Nat.pow_le_pow_right (by decide) <;> nlinarith [Nat.sub_add_cancel
    (show 2 * (k+1) ≤ (k+1)^2 by nlinarith)]

theorem unit_times (hk : 6 ≤ k) : γ * Δ = b := by
  unfold unit NativePad.base GSWOneCircular.weight
  rw [← pow_add]
  congr 1
  have h : 4 * scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
  omega

theorem factor (hk : 6 ≤ k) : γ * D = q := by
  unfold unit base modulus
  rw [← pow_add,Nat.sub_add_cancel (by unfold scale; nlinarith)]

theorem level_le (hk : 6 ≤ k) (l : lvl) : atLevel k l ≤ Δ := by
  rw [atLevel]
  have he : 2^l.val ≤ 2^(scale k^2) := by
    exact Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show l.val ≤ scale k ^ 2 from l.isLt.le)
  have hp : 0 < b := by unfold GSWOneCircular.weight; positivity
  have hq : 2^(scale k^2) = q := by unfold modulus; rfl
  have hf := he.trans_eq (hq.trans (NativePad.factor k (by omega)).symm)
  exact (Nat.div_le_div_right hf).trans_eq (Nat.mul_div_cancel_left _ hp)

/-- Use the same narrow sampler parameters, reducing its entries
at the auxiliary modulus. -/
def noise : ProbComp R :=
  (GaussianIntegerWeights.modularTable D (narrowWidth k) E).bitSampler E

theorem support_bound (z : R) (hz : z ∈ support (noise k)) : (mag z).natAbs ≤ E := by
  have he := WeightedSampler.Table.probEvent_bitSampler_eq_one_of_entries
    (GaussianIntegerWeights.modularTable D (narrowWidth k) E) E
    (fun x ↦ (mag x).natAbs ≤ narrowWidth k ^ 2)
    (fun entry hentry ↦ GaussianIntegerWeights.modularTable_entries_bounded _ _ _ entry hentry)
  have hb := (probEvent_eq_one_iff.mp he).2 z hz
  simpa only [narrowWidth,narrowPrecision,← pow_mul] using hb

def offset (x : Ks) (e : V) : V := fun i ↦ (Δ:R) * binaryEmbed x i + e i

def hint (C : Cmat) (t : Kp) (x : Ks) (e : V) : V :=
  binarySubsetSum C t + offset k x e

theorem affine (C : Cmat) (t : Kp) (x : Ks) (e : V) (i : Fin N) :
    hint k C t x e i =
      (binaryEmbed t : Fin m → R) ⬝ᵥ (fun r ↦ C r i) + (Δ:R) * binaryEmbed x i + e i := by
  have he (r : Fin m) : (if t r then C r else (0:V)) i = (binaryEmbed t r:R) * C r i := by
    cases h : t r <;> simp [h,binaryEmbed]
  simp only [hint,offset,Pi.add_apply,binarySubsetSum,Finset.sum_apply,he,dotProduct,add_assoc]

def lift (z : R) : Q := ↑(γ*z.val)

theorem lift_eq (hk : 6 ≤ k) (z : R) :
    lift k z = HelperEntropy.high (factor k hk).symm z := rfl

theorem lift_nat (hk : 6 ≤ k) (z : ℕ) : lift k (z:R) = (γ:Q) * z := by
  rw [lift,ZMod.val_natCast,← Nat.mul_mod_mul_left,factor k hk,ZMod.natCast_mod,
    ← factor k hk,Nat.cast_mul]

theorem lift_mul (hk : 6 ≤ k) (z : R) (v : ℕ) :
    lift k ((v:R)*z) = (v:Q) * lift k z := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z,← Nat.cast_mul,lift_nat k hk]
  simp only [lift,Nat.cast_mul]
  ring

theorem lift_bit (hk : 6 ≤ k) (z : R) (c : Bool) :
    lift k (z * (if c then 1 else 0)) = (z.val:Q) * lift k (if c then 1 else 0) := by
  cases c <;> simp only [Bool.false_eq_true,ite_false,mul_zero,ite_true,mul_one]
  · simp [lift]
  have hh : lift k 1 = (γ:Q) := by simpa using lift_nat k hk 1
  rw [hh,lift,Nat.cast_mul,mul_comm]

def coeff (C : Cmat) (i : Fin N) (l : lvl) (r : Fin m) : ℕ :=
  ((atLevel k l : R) * C r i).val

theorem cancel (hk : 6 ≤ k) (C : Cmat) (t : Kp) (y : V) (i : Fin N) (l : lvl) :
    lift k ((atLevel k l:R) * (binarySubsetSum C t + y) i) =
      (∑ r, (coeff k C i l r:Q) * lift k (binaryEmbed t r)) +
      lift k ((atLevel k l:R) * y i) := by
  simp only [Pi.add_apply,binarySubsetSum,Finset.sum_apply,mul_add,Finset.mul_sum,
    lift_eq k hk,map_add,map_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun r _ ↦ ?_)
  have he : (if t r then C r else (0:V)) i = C r i * (if t r then 1 else 0) := by
    cases t r <;> simp
  rw [he,← mul_assoc]
  exact lift_bit k hk _ _

theorem offset_eq (hk : 6 ≤ k) (x : Ks) (e : V) (i : Fin N) (l : lvl) :
    lift k ((atLevel k l:R) * offset k x e i) =
      (b:Q) * atLevel k l * binaryEmbed x i + (atLevel k l:Q) * lift k (e i) := by
  rw [lift_mul k hk,offset]
  have he : lift k ((Δ:R) * binaryEmbed x i + e i) =
      (b:Q) * binaryEmbed x i + lift k (e i) := by
    rw [lift_eq k hk,map_add,← lift_eq k hk,← lift_eq k hk]
    cases hx : x i
    · simp [binaryEmbed,hx,lift]
    simp only [binaryEmbed,hx,ite_true,mul_one,lift_nat k hk,← Nat.cast_mul,unit_times k hk]
  rw [he]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.NativeNoisy
