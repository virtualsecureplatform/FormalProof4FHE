import FormalProof4FHE.LWE.GSWOneCircularBitPlaneSecurity
import FormalProof4FHE.LWE.GSWOneCircularCarryWindowSummary

/-! # Exchanging a window of several digits in one uniform GSW column -/

open Matrix Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.WindowMask

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open GSWMixedStoredView
open StoredParity.Circuit (Circular)
open PrecisionGates (twoWidths twoWidths_fits)
open PairBalance (test)
open IntervalBits (bitAt frame mass)
open DigitSlice (maskAt coefficient avg layer line)
open CarryWindow (Digit Words value half Anti Fits)
open HiddenEntries (Affected)

/-! ## Replacing a dyadic window of a mask word -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)

local notation "W" => width k

local notation "z" => (2 : ZMod (modulus k))

variable {g : ℕ}
local notation "Dg" => Digit g

def extract (g l : ℕ) (a : Q) : Digit g := ↑(a.val/2^l)

def change (l : ℕ) (a : Q) (x : Dg) : Q :=
  a + z^l * ((x.val:Q) - (extract k g l a).val)

theorem read_value (l : ℕ) (a : Q) (x : Dg) (hl : l + g < W) :
    extract k g l (change k l a x) = x ∧
      (change k l a x).val / 2^(l+g+1) = a.val / 2^(l+g+1) := by
  have hq : 2^(W-(l+g+1))*2^(g+1)*2^l = modulus k := by
    rw [← pow_add,← pow_add,show W-(l+g+1)+(g+1)+l = W by omega]
    unfold modulus
    rfl
  have h := NativeInterval.replace_digit (by positivity) (by positivity) hq a ⟨x.val,x.val_lt⟩
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  unfold change extract
  rw [ZMod.val_natCast,show l+g+1 = l+(g+1) by omega,pow_add 2 l (g+1),← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul]
  refine ⟨?_,h.2⟩
  apply ZMod.val_injective
  rw [ZMod.val_natCast]
  exact h.1

theorem low (l : ℕ) (a u : Q) (hl : l ≤ W) :
    (a + z^l*u).val % 2^l = a.val % 2^l := by
  have hd : 2^l ∣ modulus k := by
    rw [show modulus k = 2^W by unfold modulus; rfl]
    exact pow_dvd_pow 2 hl
  rw [ZMod.val_add,Nat.mod_mod_of_dvd _ hd,show z = ↑(2:ℕ) by simp,
    ← Nat.cast_pow,ZMod.val_mul,ZMod.val_natCast,Nat.add_mod,Nat.mod_mod_of_dvd _ hd,
    Nat.mul_mod,Nat.mod_mod_of_dvd _ hd,Nat.mod_self,zero_mul,Nat.zero_mod,
    add_zero,Nat.mod_mod]

theorem outside (l : ℕ) (a : Q) (x : Dg) (hl : l+g < W) {t : ℕ}
    (ht : ¬ (l ≤ t ∧ t ≤ l+g)) :
    bitAt k (change k l a x) t = bitAt k a t := by
  unfold bitAt
  by_cases h : t < l
  · have hm := congrArg (fun v : ℕ ↦ v.testBit t)
      (low k l a ((x.val:Q) - (extract k g l a).val) (by omega))
    simpa only [change,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and] using hm
  have hm := congrArg (fun v : ℕ ↦ v.testBit (t-(l+g+1))) (read_value k l a x hl).2
  simpa only [Nat.testBit_div_two_pow,Nat.sub_add_cancel (by omega : l+g+1 ≤ t)] using hm

end

/-! ## Exchanging independent digits with one window of a uniform column -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Pos" => Fin (dimension k)

local notation "W" => width k

local notation "z" => (2 : ZMod (modulus k))

local notation "V" => Fin (dimension k) → ZMod (modulus k)

variable {g : ℕ}
local notation "Xs" => Words (dimension k) g
local notation "Word" d:arg => Words (dimension k) d

def window (c : Cols) (g l : ℕ) (A : Mask) : Word g := fun i ↦ extract k g l (A i c)

def offset (l : ℕ) (x : Xs) : V := fun i ↦ z^l * ((x i).val:Q)

def clear (c : Cols) (g l : ℕ) (A : Mask) :=
  A - maskAt k c (offset k l (window k c g l A))

def write (c : Cols) (l : ℕ) (A : Mask) (x : Xs) :=
  clear k c g l A + maskAt k c (offset k l x)

def SameOutside (c : Cols) (l j : ℕ) (A B : Mask) :=
  ∀ i d (t : Fin W), ¬ (d = c ∧ l ≤ t.val ∧ t.val ≤ j) →
    bitAt k (A i d) t.val = bitAt k (B i d) t.val

theorem at_column (c : Cols) (l : ℕ) (A : Mask) (x : Xs) (i : Pos) :
    write k c l A x i c = change k l (A i c) (x i) := by
  simp only [write,clear,Matrix.add_apply,Matrix.sub_apply,maskAt,Pi.single_eq_same,
    offset,window,change]
  ring

theorem fixed (c : Cols) (l : ℕ) (A : Mask) (x : Xs) (hl : l+g < W) :
    SameOutside k c l (l+g) (write k c l A x) A := by
  intro i d t ht
  by_cases hd : d = c
  · subst d
    rw [at_column]
    exact outside k l _ _ hl (fun h ↦ ht ⟨rfl,h⟩)
  simp [write,clear,maskAt,Pi.single_eq_of_ne hd]

theorem read (c : Cols) (l : ℕ) (A : Mask) (x : Xs) (hl : l+g < W) :
    window k c g l (write k c l A x) = x := by
  funext i
  unfold window
  rw [at_column]
  exact (read_value k l _ _ hl).1

theorem twice (c : Cols) (l : ℕ) (A : Mask) (x : Xs) (hl : l+g < W) :
    write k c l (write k c l A x) (window k c g l A) = A := by
  rw [write,clear,read k c l A x hl,write,add_sub_cancel_right,clear,sub_add_cancel]

def swap (c : Cols) (l : ℕ) (hl : l+g < W) : Equiv.Perm (Mask × Xs) :=
  let f := fun v : Mask × Xs ↦ (write k c l v.1 v.2,window k c g l v.1)
  have hi : Function.Involutive f := by
    rintro ⟨A,x⟩
    exact Prod.ext (twice k c l A x hl) (read k c l A x hl)
  ⟨f,f,hi,hi⟩

theorem resample (c : Cols) (l : ℕ) (hl : l+g < W) (f : Mask → ℝ) :
    (𝔼 A, f A) = 𝔼 A, 𝔼 x : Xs, f (write k c l A x) := by
  have h := Fintype.expect_equiv (swap k c l hl)
    (fun v ↦ f (write k c l v.1 v.2)) (fun v ↦ f v.1) (fun _ ↦ rfl)
  rw [NativePad.avg_prod,NativePad.avg_prod] at h
  simpa only [Finset.expect_const Finset.univ_nonempty] using h.symm

end

end FormalProof4FHE.LWE.GSWOneCircular.WindowMask
