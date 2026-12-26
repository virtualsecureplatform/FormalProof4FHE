import FormalProof4FHE.LWE.GSWOneCircularNativeBlockPrice
import FormalProof4FHE.LWE.GSWOneCircularNativeReserveCells

/-! # Counting free coordinates for a noisy hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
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

open NativeNoisy (test sample base length hint rate)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeBias (uniform_average)
open NativePad (encode freshAt fresh_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Restriction (join masks Masks joined)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeNoisy (Fits Efficient slice shift average separated fixed)

/-! ## The middle bit of a noisy helper response -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Δ" => NativePad.base k
local notation "D" => base k
local notation "R" => ZMod (base k)
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

local notation "Cells" => Finset (Fin (dimension k))
local notation "Digit" => ZMod (NativePad.base k)
local notation "Highs" => Fin (dimension k) → ZMod (NativePad.base k)
open LeftoverHash (binarySubsetSum)
open NativeDouble (free)

theorem base_eq : D = Δ * Δ := by
  unfold NativeNoisy.base NativePad.base
  rw [← pow_add]
  congr 1
  omega

def top (z : R) : Digit := ↑(z.val / Δ)
def digits (h : V) : Highs := fun i ↦ top k (h i)

theorem step (z : R) : top k (z+Δ) = top k z + 1 ∧ (z+Δ).val % Δ = z.val % Δ := by
  have hz : (z+Δ).val = (z.val + Δ) % D := by
    rw [← ZMod.val_natCast, Nat.cast_add,ZMod.natCast_zmod_val]
  have hd : Δ ∣ D := ⟨Δ,base_eq k⟩
  constructor
  · simp only [top,hz,base_eq,Nat.mod_mul_right_div_self,Nat.add_div_right _ (NeZero.pos Δ),
      ZMod.natCast_mod,Nat.cast_add,Nat.cast_one]
  rw [hz,Nat.mod_mod_of_dvd _ hd,Nat.add_mod_right]

def mask (I : Cells) (s : Ks) := Interaction.replace I (blank k) s

def addBits (I : Cells) (y : V) (s : Ks) : V :=
  fun j ↦ y j + (Δ:R) * binaryEmbed (mask k I s) j

theorem as_hint (I : Cells) (C : Cmat) (t : Kp) (η : V) (s : Ks) :
    hint k C t (mask k I s) η = addBits k I (binarySubsetSum C t + η) s := by
  funext j
  simp only [NativeNoisy.hint,NativeNoisy.offset,addBits,Pi.add_apply]
  abel

theorem high_bits (I : Cells) (y : V) (s : Ks) :
    digits k (addBits k I y s) = digits k y + binaryEmbed (mask k I s) := by
  funext j
  cases h : mask k I s j <;> simp [digits,addBits,binaryEmbed,h,(step k _).1]

/-- For a selected word this retains the low block and every high bit
except its least significant bit. All other words stay intact. -/
def visible (T : Cells) (h h' : V) :=
  ∀ j, if j ∈ T then
      (h j).val % Δ = (h' j).val % Δ ∧ (top k (h j)).val / 2 = (top k (h' j)).val / 2
    else h j = h' j

theorem free_visible (I T : Cells) (y : V) (s v : Ks)
    (ha : Apart (free k T (digits k y)) s v) :
    visible k T (addBits k I y s) (addBits k I y v) := by
  intro j
  by_cases hj : j ∈ free k T (digits k y)
  · obtain ⟨hj,hp⟩ := Finset.mem_filter.mp hj
    rw [ite_eq_left hj]
    have he := NativeDouble.even_pair k (top k (y j)) hp
    cases hs : mask k I s j <;> cases hv : mask k I v j <;>
      simp [addBits,binaryEmbed,hs,hv,(step k _).1,(step k _).2,he]
  have he : addBits k I y v j = addBits k I y s j := by
    simp only [addBits,binaryEmbed,mask,Interaction.replace,ha j hj]
    rfl
  rw [he]
  split <;> simp

theorem free_sub (I T : Cells) (ht : T ⊆ I) (h : V) (s : Ks) :
    free k T (digits k h - binaryEmbed (mask k I s)) =
      free k T (digits k h - binaryEmbed s) := by
  ext j
  simp only [free,Finset.mem_filter,Pi.sub_apply]
  by_cases hj : j ∈ T
  · simp [mask,binaryEmbed,Interaction.replace,hj,ht hj]
  simp [hj]

def addEquiv (I : Cells) (s : Ks) : (V) ≃ (V) where
  toFun y := addBits k I y s
  invFun y j := y j - (Δ:R)*binaryEmbed (mask k I s) j
  left_inv _ := funext fun _ ↦ add_sub_cancel_right _ _
  right_inv _ := funext fun _ ↦ sub_add_cancel _ _

end

/-! ## Enough free bits after observing the noisy hint -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Half" => (1/2:ℝ)^k
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)

local notation "Cells" => Finset (Fin (dimension k))
local notation "Highs" => Fin (dimension k) → ZMod (NativePad.base k)
local notation "chooseSet" => (Fin (dimension k) → ZMod (base k)) → Finset (Fin (dimension k))
open LeftoverHash (binarySubsetSum)
open NativeDouble (free)

open NativeReserve (tilt tilt_mean countFree)

def Enough (d r : ℕ) := 2*d ≤ r ∧ 2*r*k ≤ (r-2*d)^2

theorem exponent {r d j : ℕ} (he : Enough k d r) (hj : j < d) :
    let x := ((r:ℝ) - 2*d) / r
    (k:ℝ) ≤ x * ((r:ℝ) - 2*j) - r * (x^2 / 2) := by
  obtain ⟨hr,hs⟩ := he
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : (2:ℝ) * d ≤ r := by exact_mod_cast hr
  have h₂ : (2:ℝ) * r * k ≤ ((r:ℝ) - 2*d)^2 := by
    rw [← show ((2*d:ℕ):ℝ) = 2*d by push_cast; rfl,← Nat.cast_sub hr]
    exact_mod_cast hs
  have h₃ : (j:ℝ) ≤ d := Nat.cast_le.mpr hj.le
  dsimp only
  field_simp
  nlinarith only [h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃)]

theorem tail {d : ℕ} (h : Highs) (U : Cells) (he : Enough k d U.card) :
    (𝔼 s : Ks, shortfall k d (free k U (h - binaryEmbed s))) ≤ Half := by
  let x := ((U.card:ℝ) - 2*d) / U.card
  have ht : (2:ℝ)^k ≤ Real.exp k := by
    rw [← mul_one (k:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  rw [div_pow,one_pow,le_div_iff₀ (by positivity),Finset.expect_mul]
  refine le_trans (Finset.expect_le_expect ?_) (tilt_mean k h U x)
  intro s _
  unfold shortfall tilt
  split
  next hj =>
    rw [one_mul]
    exact ht.trans (Real.exp_le_exp.mpr (exponent k he hj))
  rw [zero_mul]
  exact (Real.exp_pos _).le

def available (I : Cells) (U : chooseSet) (y : V) (s : Ks) :=
  free k (U (addBits k I y s)) (digits k y)

noncomputable def failure (d : ℕ) (I : Cells) (U : chooseSet) (y : V) :=
  𝔼 s, shortfall k d (available k I U y s)

theorem failure_unit (d : ℕ) (I : Cells) (U : chooseSet) (y : V) :
    |failure k d I U y| ≤ 1 := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ?_)
  unfold shortfall
  split <;> simp

theorem failure_mean (d : ℕ) (I : Cells) (U : chooseSet)
    (hs : ∀ h, U h ⊆ I) (he : ∀ h, Enough k d (U h).card) :
    (𝔼 y, failure k d I U y) ≤ Half := by
  have ht (s : Ks) :
      (𝔼 y, shortfall k d (available k I U y s)) =
        𝔼 h, shortfall k d (free k (U h) (digits k h - binaryEmbed s)) := by
    refine Fintype.expect_equiv (addEquiv k I s) _ _ fun y ↦ ?_
    change _ = shortfall k d (free k (U (addBits k I y s))
      (digits k (addBits k I y s) - binaryEmbed s))
    rw [← free_sub k I _ (hs _),high_bits,add_sub_cancel_right]
    rfl
  unfold failure
  rw [Finset.expect_comm]
  simp_rw [ht]
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun h _ ↦ tail k _ _ (he h)

theorem failure_hash (hk : 6 ≤ k) (d : ℕ) (I : Cells) (U : (Cmat) → chooseSet)
    (hs : ∀ C h, U C h ⊆ I) (he : ∀ C h, Enough k d (U C h).card) (η : V) :
    (𝔼 t : Kp, 𝔼 C, failure k d I (U C) (binarySubsetSum C t + η)) ≤ Half + Half := by
  have hh := NativeNoisy.uniform_hash k (fun _ ↦ ()) (by
    simp only [Fintype.card_unit,one_mul]
    exact Nat.pow_le_pow_right (by decide) (NativeNoisy.capacity k hk))
    (fun _ C ↦ failure k d I (U C)) (fun _ C ↦ failure_unit k d I (U C)) η
  simp only [Finset.expect_const Finset.univ_nonempty] at hh
  exact (sub_le_iff_le_add.mp (abs_le.mp hh).2).trans
    (add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty fun C _ ↦
      failure_mean k d I (U C) (hs C) (he C)))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBlock
