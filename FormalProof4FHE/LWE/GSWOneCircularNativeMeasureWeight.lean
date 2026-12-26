import FormalProof4FHE.LWE.GSWOneCircularNativeMeasureLabels

/-! # A subset count and its low bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativePublic (run)
open NativeParity (offset offset_run)

/-! ## The number and parity of active bits in a chosen subset -/

section

variable {n : ℕ}
local notation "K" => Bits n
open NativeParity (toggle toggle_at toggle_ne toggle_inv)

def countAt (x s : K) := ∑ i : Fin n, if x i then (if s i then (1:ℕ) else 0) else 0

theorem count_le (x s : K) : countAt x s ≤ n := by
  have h (i : Fin n) : (if x i then (if s i then (1:ℕ) else 0) else 0) ≤ 1 := by
    split_ifs <;> omega
  exact (Finset.sum_le_sum fun i _ ↦ h i).trans (by simp)

def measure (x s : K) : Fin (n+1) := ⟨countAt x s,Nat.lt_succ_of_le (count_le x s)⟩

def low (a : ℕ) := decide (a%2 = 1)

def parity (x s : K) := low (countAt x s)

def Active (x : K) := ∃ i, x i = true

def check (x : K) (c : ℕ) : Form n := ⟨binaryEmbed x,c⟩

theorem dot (x s : K) : (binaryEmbed s ⬝ᵥ binaryEmbed x : ℤ) = ↑(countAt x s) := by
  rw [countAt,Nat.cast_sum,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> cases hs : s i <;> simp [binaryEmbed,hx,hs]

theorem residual_eq (x s : K) (c : ℕ) :
    residual (check x c) s = (c:ℤ) - countAt x s := by rw [residual,check,dot]

theorem measure_cell (x : K) (c : Fin (n+1)) : Cell n (fun s ↦ measure x s = c) := by
  have he : (fun s ↦ measure x s = c) = (fun s ↦ residual (check x c.val) s = 0) := by
    funext s
    apply propext
    simp only [residual_eq,Fin.ext_iff,measure]
    omega
  rw [he]
  apply one_form
  intro s
  rw [residual_eq]
  have := count_le x s
  omega

theorem parity_toggle (x s : K) (i : Fin n) (hi : x i = true) :
    parity x (NativeParity.toggle i s) = !parity x s := by
  let z := ∑ j ∈ Finset.univ.erase i, if x j then (if s j then (1:ℕ) else 0) else 0
  have he (r : K) (hr : ∀ j, j ≠ i → r j = s j) :
      countAt x r = (if r i then 1 else 0) + z := by
    rw [countAt,← Finset.add_sum_erase _ _ (Finset.mem_univ i),ite_eq_left hi]
    refine congrArg (_+·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [hr j (Finset.mem_erase.mp hj).1]
  rw [parity,parity,he _ (fun _ h ↦ toggle_ne h s),he s (fun _ _ ↦ rfl),toggle_at]
  apply Bool.eq_iff_iff.mpr
  cases s i <;> simp [low] <;> omega

theorem parity_fair (x : K) (h : Active x) (F : Bool → ℝ) :
    (𝔼 s, F (parity x s)) = (F false + F true)/2 := by
  obtain ⟨i,hi⟩ := h
  have ha : (𝔼 s, F (parity x s)) = 𝔼 s, F (parity x (NativeParity.toggle i s)) :=
    (Fintype.expect_equiv ((toggle_inv i).toPerm _) _ (fun s ↦ F (parity x s))
      fun _ ↦ rfl).symm
  have he (s : K) : F (parity x s) + F (parity x (NativeParity.toggle i s)) = F false + F true := by
    rw [parity_toggle x s i hi]
    cases parity x s <;> simp [add_comm]
  have ht : (𝔼 s, F (parity x s)) + (𝔼 s, F (parity x (NativeParity.toggle i s))) = F false + F true := by
    rw [← Finset.expect_add_distrib]
    simp only [he,Finset.expect_const Finset.univ_nonempty]
  linarith

end

/-! ## One parity label selects a half-modulus translation -/

section

variable {n m q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
variable (R t B : ℕ)

open NativeHalf (top_zero)
local notation "H" => ((q/2:ℕ) : ZMod q)

omit [NeZero q] in
theorem mul_high (he : q = 2*(q/2)) (a : ℕ) :
    (a:Q)*H = if low a then H else 0 := by
  have hx := Nat.mod_add_div a 2
  have ha := congrArg (fun j : ℕ ↦ (j:Q)*H) hx
  rw [← ha,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_comm 2,mul_assoc,top_zero he,
    mul_zero,add_zero]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h|h <;> simp [low,h]

omit [NeZero q] in
theorem mismatch_high (he : q = 2*(q/2)) (x s : K) (b : Bool) :
    (residual (check x b.toNat) s:Q) * H = if b = parity x s then 0 else H := by
  have hn : -H = H := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,top_zero he])
  rw [residual_eq,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul,mul_high he,
    mul_high he,parity]
  cases b <;> cases hd : low (countAt x s) <;> simp [show low 0 = false from rfl,
    show low 1 = true from rfl,hn]

omit [NeZero q] in
theorem high_vector (he : q = 2*(q/2)) (x s : K) (b : Bool) (j : Fin m) :
    (residual (check x b.toNat) s:Q) • (Pi.single j H : Body) =
      if b = parity x s then 0 else Pi.single j H := by
  funext c
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hc : c = j
  · subst c
    rw [Pi.single_eq_same,mismatch_high he]
    split <;> simp
  · rw [Pi.single_eq_of_ne hc,mul_zero]
    split <;> simp [hc]

theorem high_run (he : q = 2*(q/2)) (χ : ProbComp Q) (s : K) (Z : Raw) (F : Test) (x : K)
    (b : Bool) (j : Fin m) :
    run χ s (slide (check x b.toNat) (Pi.single j H) + Z) F =
      if b = parity x s then run χ s Z F else run χ s (bump j H + Z) F := by
  rw [slide_run,high_vector he]
  split
  · rw [show ((0,0) : Raw) = 0 from rfl,zero_add]
  · rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure
