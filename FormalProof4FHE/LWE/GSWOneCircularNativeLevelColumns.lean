import FormalProof4FHE.LWE.GSWOneCircularLevelBudgetSharp

/-! # Counting arrays with restricted columns and fixed row sums -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLevel
open Prediction
open NativeMoment (ones ones_le level_card central_bound)

section

variable {I : Type} [Fintype I]
local notation "L" => I → Bool
local notation "Weights" => I → Bool → ℝ
local notation "sz" => Fintype.card I

noncomputable def coin (f : Bool → ℝ) (b : Bool) :=
  if (∑ x, f x) = 0 then (1:ℝ)/2 else f b / ∑ x, f x

theorem coin_spec (f : Bool → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∀ b, 0 ≤ coin f b) ∧ coin f true + coin f false = 1 ∧
    ∀ b, f b = (∑ x, f x)*coin f b := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hf i)
  by_cases hz : (∑ b, f b) = 0
  · simp only [coin,hz,zero_mul]
    rw [Fintype.sum_bool] at hz
    refine ⟨fun _ ↦ by norm_num,by norm_num,?_⟩
    intro b
    cases b <;> linarith [hf true,hf false]
  simp only [coin,ite_eq_right hz]
  refine ⟨fun b ↦ div_nonneg (hf b) hn,?_,fun b ↦ (mul_div_cancel₀ _ hz).symm⟩
  rw [← add_div,← Fintype.sum_bool,div_self hz]

variable {a : ℕ} {δ : ℝ}

structure Fit (m a : ℕ) (δ : ℝ) : Prop where
  pos : 0 < m
  lower : 0 ≤ δ
  upper : 2*δ ≤ 1
  eq : δ * (m:ℝ) = a
  room : (8*a*2^a)^2 ≤ m ∨ (16*2^a)^2 ≤ m

/-- A uniform upper bound on a tilted level for each type of the given size. -/
structure Estimate (m a : ℕ) (δ C : ℝ) : Prop extends Fit m a δ where
  nonneg : 0 ≤ C
  level : ∀ {J : Type} [Fintype J], Fintype.card J = m → ∀ {p : J → Bool → ℝ}, Normal p →
    ∀ c, (∑ x, (∏ i, (p i (x i))^(1-δ)) * hit c x) ≤ C

theorem estimate_two {m : ℕ} (h : Fit m a δ) : Estimate m a δ 2 where
  toFit := h
  nonneg := by norm_num
  level := by
    intro J _ hs p hp c
    subst m
    exact LevelBudget.level h.lower h.upper h.pos h.eq h.room hp c

variable {C : ℝ}

theorem scaled_bound (h : Estimate sz a δ C) (F : Weights) (hf : ∀ i x, 0 ≤ F i x) (c : ℕ) :
    (∑ x : L, (∏ i, (F i (x i))^(1-δ)) * hit c x) ≤
      C * ∏ i, (∑ b, F i b)^(1-δ) := by
  let p := fun i ↦ coin (F i)
  have hp : Normal p := ⟨fun i ↦ (coin_spec _ (hf i)).1,
    fun i ↦ (coin_spec _ (hf i)).2.1⟩
  have he (i : I) (b) : (F i b)^(1-δ) = (∑ z, F i z)^(1-δ) * p i b ^(1-δ) := by
    rw [← Real.mul_rpow (Finset.sum_nonneg fun j _ ↦ hf i j) (hp.1 i b)]
    exact congrArg (fun x : ℝ ↦ x^(1-δ)) ((coin_spec _ (hf i)).2.2 b)
  simp_rw [he,Finset.prod_mul_distrib,mul_assoc,← Finset.mul_sum]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (h.level rfl hp c)
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun b _ ↦ hf i b) _)

theorem scaled (h : Fit sz a δ) (F : Weights) (hf : ∀ i x, 0 ≤ F i x) (c : ℕ) :
    (∑ x : L, (∏ i, (F i (x i))^(1-δ)) * hit c x) ≤
      2 * ∏ i, (∑ b, F i b)^(1-δ) :=
  scaled_bound (estimate_two h) F hf c

variable {n : ℕ}
local notation "Samples" => Fin n → I → Bool

def append {X : Type} (b : X) (f : Fin n → X) : Fin (n+1) → X :=
  Fin.consEquiv (fun _ ↦ X) (b,f)

theorem first {X : Type} (F : (Fin (n+1) → X) → ℝ) [Fintype X] :
    (∑ x, F x) = ∑ b, ∑ y, F (append b y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ X)),Fintype.sum_prod_type]
  rfl

def column (x : Samples) (j : I) : Bits n := fun i ↦ x i j

omit [Fintype I] in
theorem head_col (b : L) (x : Samples) (j : I) :
    column (append b x) j = append (b j) (column x j) := by
  funext i
  cases i using Fin.cases <;> simp [append,column]

noncomputable def layer (c : ℕ) (x : Samples) : ℝ := ∏ i, hit c (x i)

theorem head_layer (c : ℕ) (b : L) (x : Samples) :
    layer c (append b x) = hit c b * layer c x := by
  simp [layer,Fin.prod_univ_succ,append]

theorem grow_bound (h : Estimate sz a δ C) (c : ℕ) (F : I → Bits n → ℝ) (hf : ∀ i x, 0 ≤ F i x) :
    (∑ x : Samples, (∏ i, F i (column x i) ^ (1-δ)) * layer c x) ≤
      C^n * ∏ i, (∑ z, F i z)^(1-δ) := by
  induction n with
  | zero =>
    simp [layer]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    exact Subsingleton.elim _ _
  | succ n ih =>
    let G := fun i b (z : Bits n) ↦ F i (append b z)
    let g := fun i b ↦ ∑ z, G i b z
    have hh (i b) : 0 ≤ g i b := Finset.sum_nonneg fun z _ ↦ hf _ _
    rw [first]
    calc
      _ ≤ ∑ b : L, C^n * ((∏ i, g i (b i)^(1-δ))*hit c b) := by
        apply Finset.sum_le_sum
        intro b _
        simp only [head_col,head_layer]
        simp only [mul_comm (hit c b),← mul_assoc,← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (ih (fun i ↦ G i (b i)) (fun _ _ ↦ hf _ _)) (by unfold hit; split <;> norm_num)
      _ ≤ _ := by
        rw [← Finset.mul_sum,pow_succ,mul_assoc]
        have ht (i) : (∑ z, F i z) = ∑ b, g i b := first _
        simp_rw [ht]
        exact mul_le_mul_of_nonneg_left (scaled_bound h g hh c) (pow_nonneg h.nonneg _)

theorem grow (h : Fit sz a δ) (c : ℕ) (F : I → Bits n → ℝ) (hf : ∀ i x, 0 ≤ F i x) :
    (∑ x : Samples, (∏ i, F i (column x i) ^ (1-δ)) * layer c x) ≤
      2^n * ∏ i, (∑ z, F i z)^(1-δ) :=
  grow_bound (estimate_two h) c F hf

end

/-! ## Equal-density restrictions and the probability of simultaneous level constraints -/

section

variable {I : Type} [Fintype I]
local notation "sz" => Fintype.card I

variable {n a : ℕ} {δ d C : ℝ}
local notation "Samples" => Fin n → I → Bool

noncomputable def flag (p : Prop) : ℝ := if p then 1 else 0

noncomputable def density {X : Type} [Fintype X] (E : X → Prop) :=
  𝔼 x, flag (E x)

theorem density_nonneg {X : Type} [Fintype X] (E : X → Prop) : 0 ≤ density E :=
  Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num

theorem Fit.le {m a : ℕ} {δ : ℝ} (h : Fit m a δ) : a ≤ m := by
  have hl := mul_le_mul_of_nonneg_right (by linarith [h.upper] : δ ≤ 1) (Nat.cast_nonneg (α := ℝ) m)
  rw [h.eq,one_mul] at hl
  exact_mod_cast hl

theorem Fit.pow {m a : ℕ} {δ x : ℝ} (h : Fit m a δ) (hx : 0 ≤ x) :
    (x^(1-δ))^m = x^(m-a) := by
  rw [← Real.rpow_mul_natCast hx,sub_mul,h.eq,one_mul,← Nat.cast_sub h.le,Real.rpow_natCast]

theorem factor_count_bound (C : ℝ) (h : Fit sz a δ) (y : ℝ) (hy : 0 ≤ y) :
    C^n * (((2:ℝ)^n * y)^(1-δ))^sz / (2^sz)^n =
      (C/(2:ℝ)^a)^n * y^(sz-a) := by
  rw [h.pow (by positivity),mul_pow,div_pow C,← pow_mul (2:ℝ),← pow_mul (2:ℝ),← pow_mul (2:ℝ)]
  have hu : (2:ℝ)^(sz*n) = 2^(n*(sz-a)) * 2^(a*n) := by
    rw [← pow_add,mul_comm a,← mul_add,Nat.sub_add_cancel h.le,mul_comm]
  rw [hu]
  field_simp

theorem factor_count (h : Fit sz a δ) (y : ℝ) (hy : 0 ≤ y) :
    (2:ℝ)^n * (((2:ℝ)^n * y)^(1-δ))^sz / (2^sz)^n =
      (2/(2:ℝ)^a)^n * y^(sz-a) :=
  factor_count_bound 2 h y hy

theorem columns_bound (h : Estimate sz a δ C) (c : ℕ) (S : I → Bits n → Prop)
    (hs : ∀ i, density (S i) = d) :
    (𝔼 x : Samples, flag ((∀ i, S i (column x i)) ∧ (∀ j, ones (x j) = c))) ≤
      (C/(2:ℝ)^a)^n * d^(sz-a) := by
  let F := fun i z ↦ flag (S i z)
  have hf (i z) : 0 ≤ F i z := by unfold F flag; split <;> norm_num
  have hu := grow_bound h c F hf
  have he (x : Samples) : flag ((∀ i, S i (column x i)) ∧ (∀ j, ones (x j) = c)) =
      (∏ i, F i (column x i) ^ (1-δ)) * layer c x := by
    by_cases hi : ∀ i, S i (column x i)
    · by_cases hj : ∀ j, ones (x j) = c
      · simp [flag,F,hi,layer,hit,hj]
      have he := hj
      push Not at he
      obtain ⟨j,hj'⟩ := he
      have hz : layer c x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj')
      simp [flag,hi,hj,hz]
    have hh := hi
    push Not at hh
    obtain ⟨i,hi'⟩ := hh
    have hz : (∏ j, F j (column x j) ^ (1-δ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [show F i (column x i) = 0 from ite_eq_right hi',Real.zero_rpow
          (by linarith [h.upper] : 1-δ ≠ 0)])
    simp [flag,hi,hz]
  have ht (i) : (∑ z, F i z) = (2:ℝ)^n * d := by
    rw [← hs i,density,Fintype.expect_eq_sum_div_card]
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
    rfl
  simp_rw [ht] at hu
  rw [Finset.prod_const,Finset.card_univ] at hu
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp h.pos
  have hd : 0 ≤ d := (density_nonneg _).trans_eq (hs i)
  simp only [he,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact (div_le_div_of_nonneg_right hu (by positivity)).trans_eq (factor_count_bound C h.toFit d hd)

theorem columns (h : Fit sz a δ) (c : ℕ) (S : I → Bits n → Prop)
    (hs : ∀ i, density (S i) = d) :
    (𝔼 x : Samples, flag ((∀ i, S i (column x i)) ∧ (∀ j, ones (x j) = c))) ≤
      (2/(2:ℝ)^a)^n * d^(sz-a) :=
  columns_bound (estimate_two h) c S hs

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLevel
