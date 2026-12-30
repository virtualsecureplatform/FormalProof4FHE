import FormalProof4FHE.LWE.GSWOneCircularTicketShiftCollision

/-! # Moving a random interval table together with all its public subset sums -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SubsetShift
open Finset
open TicketShift (hit label collision)
open LeftoverHash (binarySubsetSum)
open IntervalCover (errors)

/-! ## A conditional collision bound for tests of a sampled value -/

section

variable {A I Y : Type} [Fintype A] [Nonempty A] [Fintype I]
  [Fintype Y] [DecidableEq Y]

noncomputable def mass (P : I → Y) (y : Y) := 𝔼 i, hit (P i) y

theorem test (P : I → Y) (f : Y → ℝ) :
    (𝔼 i, f (P i)) = ∑ y, f y * mass P y := by
  simp only [mass,mul_expect,← expect_sum_comm]
  exact expect_congr rfl fun i _ ↦ by simp [hit,eq_comm]

theorem inner (P Q : I → Y) :
    (∑ y, mass P y * mass Q y) = 𝔼 i, 𝔼 j, hit (P i) (Q j) := by
  simp only [mass,expect_mul]
  simp only [mul_expect,← expect_sum_comm]
  refine expect_congr rfl fun i _ ↦ expect_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (P i)]
  · simp [hit,eq_comm]
  · intro y _ hy
    simp [hit,Ne.symm hy]
  · simp

theorem moment (P Q : I → Y) :
    (∑ y, (mass P y - mass Q y)^2) =
      𝔼 i, 𝔼 j, (hit (P i) (P j) - hit (P i) (Q j) -
        hit (Q i) (P j) + hit (Q i) (Q j)) := by
  have he (a b : ℝ) : (a-b)^2 = a*a - a*b - b*a + b*b := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,inner,expect_add_distrib,expect_sub_distrib]

theorem local_bound (P Q : I → Y) (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    ((𝔼 i, f (P i)) - 𝔼 i, f (Q i))^2 ≤
      Fintype.card Y * (∑ y, (mass P y - mass Q y)^2) := by
  rw [test,test,← sum_sub_distrib]
  simp only [← mul_sub]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h (y : Y) : f y ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (hf y).1 (hf y).2 2
  simpa using sum_le_sum (s := univ) (fun y _ ↦ h y)

theorem bound (P Q : A → I → Y) (F : A → Y → ℝ) (hf : ∀ a y, F a y ∈ Set.Icc 0 1)
    {δ : ℝ} (h : (𝔼 a, ∑ y, (mass (P a) y - mass (Q a) y)^2) ≤ δ) :
    |(𝔼 a, 𝔼 i, F a (P a i)) - 𝔼 a, 𝔼 i, F a (Q a i)| ≤
      Real.sqrt (Fintype.card Y * δ) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,← expect_sub_distrib]
  let v (a : A) := (𝔼 i, F a (P a i)) - 𝔼 i, F a (Q a i)
  have hs := expect_mul_sq_le_sq_mul_sq univ (fun _ : A ↦ (1:ℝ)) v
  simp only [one_mul,one_pow,expect_const univ_nonempty] at hs
  refine hs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
  rw [mul_expect]
  exact expect_le_expect fun a _ ↦ local_bound (P a) (Q a) _ (hf a)

end

/-! ## Accounting for equal and distinct selectors -/

section

variable {A I Y : Type} [Fintype A] [Nonempty A] [Fintype I]
  [DecidableEq Y]

def term (P Q : A → I → Y) (i j : I) (a : A) : ℝ :=
  hit (P a i) (P a j) - hit (P a i) (Q a j) - hit (Q a i) (P a j) + hit (Q a i) (Q a j)

omit [Fintype I] in
theorem diagonal (P Q : A → I → Y) (i : I) : (𝔼 a, term P Q i i a) ≤ 2 := by
  refine expect_le univ_nonempty fun a _ ↦ ?_
  unfold term
  linarith only [(TicketShift.hit_range (P a i) (P a i)).2,
    (TicketShift.hit_range (Q a i) (Q a i)).2,
    (TicketShift.hit_range (P a i) (Q a i)).1,
    (TicketShift.hit_range (Q a i) (P a i)).1]

variable [Nonempty I] [Fintype Y]

theorem average (P Q : A → I → Y) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → (𝔼 a, term P Q i j a) ≤ δ) :
    (𝔼 a, ∑ y, (mass (P a) y - mass (Q a) y)^2) ≤ δ + 2 / Fintype.card I := by
  simp only [moment]
  change (𝔼 a, 𝔼 i, 𝔼 j, term P Q i j a) ≤ _
  rw [expect_comm]
  refine expect_le univ_nonempty fun i _ ↦ ?_
  rw [expect_comm]
  have he (j : I) : (𝔼 a, term P Q i j a) ≤ δ + (if j = i then 2 else 0) := by
    by_cases hj : j = i
    · subst j
      simpa only [ite_true] using (diagonal P Q i).trans (le_add_of_nonneg_left hd)
    simpa only [hj,ite_false,add_zero] using h i j (Ne.symm hj)
  refine (expect_le_expect (s := univ) fun j _ ↦ he j).trans_eq ?_
  rw [expect_add_distrib,expect_const univ_nonempty,Fintype.expect_eq_sum_div_card]
  simp

theorem compare (P Q : A → I → Y) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → (𝔼 a, term P Q i j a) ≤ δ)
    (F : A → Y → ℝ) (hf : ∀ a y, F a y ∈ Set.Icc 0 1) :
    |(𝔼 a, 𝔼 i, F a (P a i)) - 𝔼 a, 𝔼 i, F a (Q a i)| ≤
      Real.sqrt (Fintype.card Y * (δ+2 / Fintype.card I)) :=
  bound P Q F hf (average P Q hd h)

end

/-! ## Selectors translated independently of the sampled interval table -/

section

variable {q r m B : ℕ} [NeZero q] {I : Type}
local notation "G" => ZMod q
local notation "Bits" => Fin m → Bool
local notation "E" => Fin m → Fin (2*r+1)
local notation "D" => ((2:ℝ)*r+1)

theorem off (hq : 2*r+1 ≤ q) (hr : 2*B ≤ r)
    (s : I → Bits) (hs : Function.Injective s) (d : I → ℤ) (hd : ∀ i, (d i).natAbs ≤ B)
    (i j : I) (hi : i ≠ j) :
    (𝔼 e : E, term (fun e k ↦ label q e (s k)) (fun e k ↦ label q e (s k) + d k) i j e) ≤
      4*B / D^2 := by
  have hn : s i ≠ s j := hs.ne hi
  have ha : (d j-d i).natAbs ≤ 2*B := by
    have := hd i
    have := hd j
    omega
  have h₁ := collision hq hn 0 (d j) (by have := hd j; omega)
  have h₂ := collision hq hn (d i) 0 (by have := hd i; omega)
  have h₃ := collision hq hn (d i) (d j) (ha.trans hr)
  simp only [Int.cast_zero,add_zero,zero_sub,sub_zero,Int.natAbs_neg] at h₁ h₂
  have hw {a b : ℕ} (hh : a ≤ b) : (a:ℝ)/D^2 ≤ (b:ℝ)/D^2 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)
  have h := (le_abs_self _).trans (h₃.trans (hw ha))
  push_cast at h
  simp only [term,expect_sub_distrib,expect_add_distrib]
  have hl := (abs_le.mp (h₁.trans (hw (hd j)))).1
  have hu := (abs_le.mp (h₂.trans (hw (hd i)))).1
  simp only [div_eq_mul_inv] at hl hu h ⊢
  linarith only [hl,hu,h]

noncomputable def gap (q r B size : ℕ) :=
  Real.sqrt ((q:ℝ) * (4*B/((2:ℝ)*r+1)^2 + 2/size))

/-- The observer may retain the entire error table. The shift may
depend on the selector but must be chosen independently of that table. -/
theorem smooth [Fintype I] [Nonempty I] (hq : 2*r+1 ≤ q) (hr : 2*B ≤ r)
    (s : I → Bits) (hs : Function.Injective s) (d : I → ℤ) (hd : ∀ i, (d i).natAbs ≤ B)
    (F : E → G → ℝ) (hf : ∀ e y, F e y ∈ Set.Icc 0 1) :
    |(𝔼 e, 𝔼 i, F e (label q e (s i))) - 𝔼 e, 𝔼 i, F e (label q e (s i) + d i)| ≤
      gap q r B (Fintype.card I) := by
  have h := compare _ _ (by positivity) (off hq hr s hs d hd) F hf
  simpa only [ZMod.card,gap] using h

end

/-! ## Offset required by a simultaneous shift of the source table -/

section

variable {q r m B : ℕ} {I : Type}
local notation "G" => ZMod q
local notation "Bits" => Fin m → Bool

variable {n : ℕ}
local notation "Errors" => Fin m → ZMod q

def adjustment (x : Fin m → ℤ) (y : ℤ) (b : Bits) := y - binarySubsetSum x b

theorem adjustment_le (x : Fin m → ℤ) (y : ℤ) (b : Bits)
    (hx : ∀ i, (x i).natAbs ≤ B) (hy : y.natAbs ≤ B) :
    (adjustment x y b).natAbs ≤ (m+1)*B := by
  have hu (i : Fin m) : |if b i then x i else 0| ≤ (B:ℤ) := by
    split
    · rw [← Int.natCast_natAbs]
      exact_mod_cast hx i
    · simp
  have hh : |binarySubsetSum x b| ≤ (m:ℤ) * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using (sum_le_sum (s := univ) fun i _ ↦ hu i)
  unfold adjustment
  rw [← Int.ofNat_le,Int.natCast_natAbs]
  push_cast
  have ht : |y| ≤ (B:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hy
  linarith only [abs_sub y (binarySubsetSum x b),hh,ht]

theorem adjust (x : Fin m → ℤ) (y : ℤ) (b : Bits) (v : Errors) :
    binarySubsetSum (v + fun i ↦ (x i:G)) b + (adjustment x y b:G) =
      binarySubsetSum v b + (y:G) := by
  have he : binarySubsetSum (v + fun i ↦ (x i:G)) b =
      binarySubsetSum v b + (↑(binarySubsetSum x b):G) := by
    simp only [binarySubsetSum,Int.cast_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by cases b i <;> simp
  rw [he,adjustment,Int.cast_sub]
  abel

end

/-! ## A common table and all its subset sums -/

section

variable {q r m B : ℕ} [NeZero q] {I : Type}
local notation "G" => ZMod q
local notation "Bits" => Fin m → Bool
local notation "E" => Fin m → Fin (2*r+1)

variable {n : ℕ}
local notation "Errors" => Fin m → ZMod q
local notation "Values" => Fin n → ZMod q
local notation "Tape" => Fin n → I

noncomputable def error (q r m n B size : ℕ) :=
  n * gap q r ((m+1)*B) size + m * ((B:ℝ)/(2*r+1))

variable [Fintype I] [Nonempty I] {O : Type}

/-- The same noisy table supplies all subset sums. The observer is
given both the table and the outputs. The two offset vectors may be
correlated, and are fixed before sampling this table and its selectors. -/
theorem together (hq : 2*r+1 ≤ q) (hr : 2*((m+1)*B) ≤ r)
    (s : I → Bits) (hs : Function.Injective s)
    (x : Fin m → ℤ) (y : Fin n → ℤ)
    (hx : ∀ j, (x j).natAbs ≤ B) (hy : ∀ j, (y j).natAbs ≤ B)
    (measure : O → ℝ) (hm : ∀ v, measure v ∈ Set.Icc 0 1) (F : Errors → Values → O) :
    |(𝔼 e : E, 𝔼 t : Tape, measure (F (errors r e) (fun j ↦ label q e (s (t j))))) -
      𝔼 e : E, 𝔼 t : Tape, measure (F (errors r e + fun i ↦ (x i:G))
        (fun j ↦ label q e (s (t j)) + y j))| ≤ error q r m n B (Fintype.card I) := by
  let L (_ : Fin n) (e : E) (i : I) := label q e (s i)
  let R (j : Fin n) (e : E) (i : I) := L j e i + adjustment x (y j) (s i)
  have hg (j : Fin n) (K : E → G → O) :
      |(𝔼 e, 𝔼 i, measure (K e (L j e i))) - 𝔼 e, 𝔼 i, measure (K e (R j e i))| ≤
        gap q r ((m+1)*B) (Fintype.card I) :=
    smooth hq hr s hs (fun i ↦ adjustment x (y j) (s i))
      (fun _ ↦ adjustment_le _ _ _ hx (hy j)) (fun e v ↦ measure (K e v)) (fun _ _ ↦ hm _)
  have ht := TicketShift.product measure L R hg (fun e ↦ F (errors r e))
  refine (abs_sub_le _ _ _).trans (add_le_add ht ?_)
  rw [abs_sub_comm,expect_comm,expect_comm (ι := E) (κ := Tape),← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun t _ ↦ ?_)
  let K (v : Errors) := F v (fun j ↦ binarySubsetSum v (s (t j)) + adjustment x (y j) (s (t j)))
  have hu := TicketShift.shift_table (r := r) measure hm K x hx
  simpa only [K,adjust,R,L,label] using hu

end

end FormalProof4FHE.LWE.GSWOneCircular.SubsetShift
