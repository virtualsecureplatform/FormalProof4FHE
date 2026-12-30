import FormalProof4FHE.LWE.GSWOneCircularPublicRefreshSecurity

/-! # Density and phase of the randomized refresh input -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SmudgedRow
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeResize (ready)
open FreeSet (aux rounds)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PrecisionBudget (span)

open RefreshStep (Near value liftBit)

open PublicRefresh (row)

/-! ## Density under injection into a larger space -/

section
variable {A C : Type} [Fintype A] [Fintype C]

/-- Upper bound the density of the image in terms of its relative size. -/
theorem compare (h : Fintype.card C = 8 * Fintype.card A) (e : A → C)
    (he : Function.Injective e) (f : C → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (𝔼 x, f (e x)) ≤ 8 * (𝔼 y, f y) := by
  classical
  have hl : ∑ x, f (e x) ≤ ∑ y, f y := by
    rw [← Finset.sum_image (f := f) (s := Finset.univ) he.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ ↦ hf y)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,h,Nat.cast_mul,
    Nat.cast_ofNat,div_mul_eq_div_div_swap,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)

end

/-! ## A fresh mask and an independent short response offset -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "step₀" => 2^(width (FreeSet.index k)-3)
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))

def offset (u : Ω) : R := (u.val : R) - ↑(2^(w-4) : ℕ)
def bump (u : Ω) : Row := (0,offset k u)
def exactRow (s : Ks) (z : A₀) : Row := (z,binaryEmbed s ⬝ᵥ z)
def sample (s : Ks) (Y : Row) (v : A₀ × Ω) := Y + exactRow k s v.1 + bump k v.2

theorem base (hw : 3 ≤ w) : p = 8 * step₀ := by
  have hp : p = 2^w := by unfold modulus; rfl
  rw [hp,show (8:ℕ)=2^3 by decide,← pow_add,show 3+(w-3)=w by omega]

theorem offset_injective (hw : 3 ≤ w) : Function.Injective (offset k) := by
  intro u v h
  have hu := u.val_lt
  have hv := v.val_lt
  have hp := base k hw
  have h₀ : (u.val : R) = (v.val : R) := sub_left_inj.mp h
  have h₁ := congrArg ZMod.val h₀
  rw [ZMod.val_natCast_of_lt (by omega : u.val < p),
    ZMod.val_natCast_of_lt (by omega : v.val < p)] at h₁
  exact ZMod.val_injective _ h₁

theorem injective (hw : 3 ≤ w) (s : Ks) (Y : Row) :
    Function.Injective (sample k s Y) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have he : i = j := by
    have h₁ := congrArg Prod.fst h
    simpa only [sample,bump,exactRow,Prod.fst_add,add_zero,add_right_inj] using h₁
  subst j
  have h₂ := congrArg Prod.snd (add_left_cancel h)
  exact Prod.ext rfl (offset_injective k hw h₂)

theorem smooth (hw : 3 ≤ w) (s : Ks) (Y : Row) (f : Row → ℝ) (hf : ∀ V, 0 ≤ f V) :
    (𝔼 z : A₀, 𝔼 u : Ω, f (Y + exactRow k s z + bump k u)) ≤ 8 * (𝔼 V, f V) := by
  have hc : Fintype.card (Row) = 8 * Fintype.card (A₀ × Ω) := by
    simp only [Fintype.card_prod,ZMod.card]
    rw [mul_left_comm 8]
    exact congrArg (Fintype.card (A₀) * ·) (base k hw)
  have ht := compare hc _ (injective k hw s Y) f hf
  rwa [NativePad.avg_prod] at ht

end

/-! ## The randomized row stays inside the valid bit regions -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "step₀" => 2^(width (FreeSet.index k)-3)
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))

def tolerance := 7*2^(w-5)

structure Ready : Prop extends RefreshStep.Ready k where
  large : 7 ≤ w

theorem of_large (h : RefreshStep.Ready k) (hr : 7 ≤ rounds k) : Ready k := by
  have hr₀ : rounds k ≤ span k := Nat.log_le_self _ _
  have hr₁ : rounds k ≤ w :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < span k)).trans (FreeSet.below k)
  exact ⟨h,hr.trans hr₁⟩

theorem ready : ∀ᶠ i in atTop, Ready i := by
  filter_upwards [RefreshStep.ready,FreeSet.growing.eventually (eventually_ge_atTop 7)]
    with i hi hr using of_large i hi hr

theorem allowance (hr : Ready k) :
    step₀ + 4*E₀ + B + 2^(w-4) ≤ tolerance k ∧ 4*tolerance k < p := by
  have hw := hr.large
  have he : B + 4*E₀ ≤ 2^(w-5) := by
    refine hr.output.trans ?_
    change (2^(w/3/3))^2 ≤ 2^(w-5)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : (2:ℕ)^(w-4) = 2*2^(w-5) := by
    rw [← pow_succ',show w-5+1=w-4 by omega]
  have h₂ : step₀ = 2*2^(w-4) := by
    rw [← pow_succ',show w-4+1=w-3 by omega]
  have h₃ := base k hr.width_ok
  have h₄ : 0 < (2:ℕ)^(w-5) := by positivity
  unfold tolerance
  omega

theorem offset_bound (hr : Ready k) (u : Ω) :
    (LatticeCrypto.centeredRepr (offset k u)).natAbs ≤ 2^(w-4) := by
  have hw := hr.large
  apply RefreshStep.midpoint
  rw [← pow_succ',show w-4+1=w-3 by omega]
  exact u.val_lt.le

theorem add_value (s : Ks) (Y V : Row) : value s (Y+V) = value s Y + value s V := by
  simp only [value,Prod.snd_add,Prod.fst_add,dotProduct_add]
  abel

theorem zero (s : Ks) (c : Col) {X : Tr} (hx : X ∈ support (trial s)) :
    Near s (row k c X) 0 B := by
  have ht := PublicRefresh.phases k s c false hx
  simpa only [PublicRefresh.initial,liftBit,Bool.false_eq_true,↓reduceIte,add_zero,Prod.mk.eta]
    using ht

theorem valid (hr : Ready k) {s : Ks} {Y V : Row} {u : Bool}
    (hy : Near s Y (liftBit p u) (step₀+4*E₀)) (hv : Near s V 0 B) (z : Ω) :
    Near s (Y + V + bump k z) (liftBit p u) (tolerance k) := by
  rw [Near,sub_zero] at hv
  have hb : value s (bump k z) = offset k z := by simp [value,bump]
  rw [Near,add_value,add_value,hb,show value s Y + value s V + offset k z - liftBit p u =
    value s Y - liftBit p u + value s V + offset k z by abel]
  refine (centeredRepr_add_natAbs_le _ _).trans ?_
  refine (Nat.add_le_add ?_ (offset_bound k hr z)).trans (allowance k hr).1
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add hy hv)

end

end FormalProof4FHE.LWE.GSWOneCircular.SmudgedRow
