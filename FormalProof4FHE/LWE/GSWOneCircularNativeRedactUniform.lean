import FormalProof4FHE.LWE.GSWOneCircularNativeRedactBoundary

/-! # Joint carry bounds for the actual GSW corrections -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRedact
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeCarry (turn shift model Place)
open NativeHints (reference address expose observeBody response body_formula)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW

/-! ## Uniformity from one varying mask coordinate -/

section

variable {q n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q

omit [NeZero q] in
theorem linear (s : K) {i : Fin n} (hi : s i = true) (j : Fin m)
    (z : Q) (A : Mask) :
    (binaryEmbed s ᵥ* (A + Matrix.of (fun r _ ↦ Pi.single i z r))) j =
      (binaryEmbed s ᵥ* A) j + z := by
  rw [vecMul_add,Pi.add_apply]
  change _ + (binaryEmbed s ⬝ᵥ Pi.single i z) = _
  rw [dotProduct_single]
  simp [binaryEmbed,hi]

theorem uniform (s : K) (hs : ∃ i, s i = true) (j : Fin m) (b : Q) (f : Q → ℝ) :
    (𝔼 A : Mask, f ((binaryEmbed s ᵥ* A) j + b)) = 𝔼 z, f z := by
  obtain ⟨i,hi⟩ := hs
  have step (z : Q) : (𝔼 A : Mask, f ((binaryEmbed s ᵥ* A) j + b)) =
      𝔼 A : Mask, f ((binaryEmbed s ᵥ* A) j + b + z) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (Matrix.of (fun r _ ↦ Pi.single i z r)))
      _ _ fun A ↦ ?_
    rw [Equiv.coe_addRight,linear s hi,add_right_comm]
  calc
    _ = 𝔼 z : Q, 𝔼 A : Mask, f ((binaryEmbed s ᵥ* A) j + b + z) := by
      simp only [← step,Finset.expect_const Finset.univ_nonempty]
    _ = _ := by
      rw [Finset.expect_comm]
      have hh (x : Q) : (𝔼 z : Q, f (x + z)) = 𝔼 z, f z :=
        Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
      simp only [hh,Finset.expect_const Finset.univ_nonempty]

theorem sum_cost (s : K) (hs : ∃ i, s i = true) (b z : Body) (h : Fin m → ℕ)
    (r : ℕ) :
    (𝔼 A : Mask, ∑ j, change (h j) r (z j) (((binaryEmbed s ᵥ* A) + b) j)) =
      ∑ j, cost (h j) r (z j) := by
  rw [Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ uniform s hs j (b j) (change _ _ _)

def upper (h : Fin m → ℕ) (r : ℕ) (b : Body) : Fin m → ℕ := fun j ↦ coarse (h j) r (b j)

omit [NeZero q] in
theorem union_bound (h : Fin m → ℕ) (r : ℕ) (b z : Body) (x y : ℝ)
    (hb : |x-y| ≤ 1) (hf : upper h r b = upper h r (b+z) → x = y) :
    |x-y| ≤ ∑ j, change (h j) r (z j) (b j) := by
  have hn (j : Fin m) : 0 ≤ change (h j) r (z j) (b j) := by
    unfold change
    split <;> norm_num
  by_cases he : upper h r b = upper h r (b+z)
  · rw [hf he,sub_self,abs_zero]
    exact Finset.sum_nonneg fun i _ ↦ hn i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  have h₁ : change (h j) r (z j) (b j) = 1 := ite_eq_right hj
  exact hb.trans (h₁.symm.le.trans
    (Finset.single_le_sum (f := fun j ↦ change (h j) r (z j) (b j))
      (fun i _ ↦ hn i) (Finset.mem_univ j)))

theorem compare (s : K) (b z : Body) (h : Fin m → ℕ) (r : ℕ)
    (hs : (∃ i, s i = true) ∨ z = 0) (F : Mask → Body → ℝ)
    (hb : ∀ A x y, |F A x - F A y| ≤ 1)
    (hf : ∀ A x, upper h r x = upper h r (x+z) → F A (x+z) = F A x)
    {δ : ℝ} (hp : 0 ≤ δ) (hd : ∀ j, cost (h j) r (z j) ≤ δ) :
    |(𝔼 A : Mask, F A (binaryEmbed s ᵥ* A + b + z)) -
      𝔼 A : Mask, F A (binaryEmbed s ᵥ* A + b)| ≤ m*δ := by
  rcases hs with hs|rfl
  · rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans ?_
    refine (Finset.expect_le_expect (fun A _ ↦ union_bound h r (binaryEmbed s ᵥ* A + b) z _ _
      (hb A _ _) (hf A _))).trans ?_
    rw [sum_cost s hs b z h r]
    exact (Finset.sum_le_sum fun j _ ↦ hd j).trans (by simp)
  simp only [add_zero,sub_self,abs_zero]
  positivity

end

/-! ## The high bits of every response after the omitted interval -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
variable {d : ℕ} (ι : NativeXor.Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

local notation "delta" s:arg => shift k T (turn ι s)

def height (c : Fin M) := match address k c with
  | none => 0
  | some a => a.2.2.val+1

def step (c : Fin M) := 2^(height k c)

def high (g : ℕ) (b : Body) : Fin M → ℕ := upper (step k) (2^g) b

theorem high_pair (g : ℕ) (b : Body) (i j : Fin N) (ℓ : Fin Wg) :
    high k g b (levelRow k (i,j.succ) ℓ) =
      (b (levelRow k (i,j.succ) ℓ)).val / 2^(ℓ.val+1+g) := by
  simp [high,upper,coarse,step,height,NativeHints.address_pair,Nat.div_div_eq_div_mul,pow_add]

theorem step_cost (s : Ks) (g : ℕ) (c : Fin M) :
    cost (step k c) (2^g) ((delta s) c) ≤ (1/2:ℝ)^g := by
  refine powers (show modulus k = 2^width k by unfold modulus; rfl) ?_ _ ?_
  · unfold height
    cases address k c with
    | none => exact Nat.zero_le _
    | some a => exact a.2.2.isLt
  unfold height shift
  cases address k c with
  | none => exact .inl rfl
  | some a =>
    dsimp only
    split
    · rcases NativeCarry.turn_values («R» := R) ι s a.1 a.2.1 with h|h|h
      · left; simp [h]
      · right; right; simp [h,pow_succ]
      · right; left; simp [h,pow_succ]
    exact .inl rfl

theorem blank (s : Ks) (hs : ¬∃ i, s i = true) : delta s = 0 := by
  have h (i : Fin N) : s i = false := Bool.eq_false_iff.mpr (fun e ↦ hs ⟨i,e⟩)
  have ht (i : Fin N) : NativeXor.code ι s i = false := by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨⟨a,x,y⟩,rfl⟩ := hi
      have ha (u : Option (Fin d)) : NativeXor.anchor ι a u s = false := by
        cases u <;> simp [NativeXor.anchor,h]
      rw [NativeXor.code_at,NativeXor.parity,ha,ha]
      rfl
    exact NativeXor.code_outside _ _ _ hi
  funext c
  unfold shift
  cases address k c <;> simp [turn,ht,NativeXor.val]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRedact
