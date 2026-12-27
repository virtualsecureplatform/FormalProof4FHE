import FormalProof4FHE.LWE.GSWOneCircularNativeLevelColumns

/-! # High moments on restricted sets of rows and bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSparse
open Prediction NativeMoment
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)
open NativeLevel (Fit flag column density density_nonneg Estimate estimate_two columns_bound)

section

variable {n r a m : ℕ} {δ d C : ℝ} {I : Type} [Fintype I]
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)
local notation "A" => Fin n → I → Bool
local notation "sz" => Fintype.card I
local notation "Sets" => I → Bits n → Prop

def Sparse (S : Sets) (F : (A) → G → ℝ) :=
  ∀ x, (¬ ∀ i, S i (column x i)) → ∀ z, F x z = 0

def reflect (n : ℕ) : Equiv.Perm (Bits n) :=
  Function.Involutive.toPerm (fun x i ↦ !(x i)) (by intro x; funext i; simp)

def copy (S : Sets) : I ⊕ I → Bits n → Prop :=
  Sum.elim S (fun i x ↦ S i (reflect n x))

omit [Fintype I] in
theorem copy_size (S : Sets) (hs : ∀ i, density (S i) = d) :
    ∀ j, density (copy S j) = d := by
  rintro (i|i)
  · exact hs i
  rw [← hs i]
  exact Fintype.expect_equiv (reflect n) _ _ fun _ ↦ rfl

theorem copy_sparse {S : Sets} {F : (A) → G → ℝ}
    (h : Sparse S F) : Sparse (copy S) (merge F) := by
  intro x hx z
  by_cases h₁ : ∀ i, S i (column (pair.symm x).1 i)
  · have h₂ : ¬ ∀ i, S i (column (pair.symm x).2 i) := by
      intro he
      exact hx (fun j ↦ by cases j with
        | inl i => exact h₁ i
        | inr i => exact he i)
    simp only [merge,auto,h _ h₂,mul_zero,Finset.expect_const_zero]
  simp only [merge,auto,h _ h₁,zero_mul,Finset.expect_const_zero]

theorem base_bound (hG : Covers r G) (fit : Estimate sz a δ C) (hr : sz ≤ 2^r)
    (c : ℕ) (hc : c ≤ sz) (S : Sets) (hs : ∀ i, density (S i) = d)
    (F : (A) → G → ℝ) (hf : ∀ x z, |F x z| ≤ 1)
    (hb : ∀ x, Balanced r (F x)) (he : Sparse S F) :
    (𝔼 T : Rows, mean c F T) ≤ (C/(2:ℝ)^a)^n * d^(sz-a) := by
  unfold mean
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect (fun x _ ↦ ?_)).trans (columns_bound fit c S hs)
  unfold flag
  split
  · exact Finset.expect_le Finset.univ_nonempty fun T _ ↦ (le_abs_self _).trans (hf _ _)
  next h =>
    by_cases hx : ∀ i, S i (column x i)
    · have h' : ¬ ∀ j, ones (x j) = c := fun hh ↦ h ⟨hx,hh⟩
      push Not at h'
      obtain ⟨i,hi⟩ := h'
      have hl := ones_le (x i)
      have hn : NativeMoment.weight c x i ≠ 0 := by unfold NativeMoment.weight; omega
      exact le_of_eq (zero_row hG c x _ (hb _) i hn (by unfold NativeMoment.weight; omega))
    simp [he x hx]

theorem base (hG : Covers r G) (fit : Fit sz a δ) (hr : sz ≤ 2^r)
    (c : ℕ) (hc : c ≤ sz) (S : Sets) (hs : ∀ i, density (S i) = d)
    (F : (A) → G → ℝ) (hf : ∀ x z, |F x z| ≤ 1)
    (hb : ∀ x, Balanced r (F x)) (he : Sparse S F) :
    (𝔼 T : Rows, mean c F T) ≤ (2/(2:ℝ)^a)^n * d^(sz-a) :=
  base_bound hG (estimate_two fit) hr c hc S hs F hf hb he

theorem iterated_bound (hG : Covers r G) (fit : Estimate m a δ C) (hr : m ≤ 2^r)
    (h : ℕ) (hs : 2^h * sz = m) (c : ℕ) (hc : c ≤ sz)
    (S : Sets) (hd : ∀ i, density (S i) = d)
    (F : (A) → G → ℝ) (hf : ∀ x z, |F x z| ≤ 1)
    (hb : ∀ x, Balanced r (F x)) (he : Sparse S F) :
    (𝔼 T : Rows, mean c F T ^ (2^h)) ≤ K^(2^h-1) * ((C/(2:ℝ)^a)^n * d^(m-a)) := by
  induction h generalizing I c with
  | zero =>
    rw [pow_zero,one_mul] at hs
    subst m
    simpa using base_bound hG fit hr c hc S hd F hf hb he
  | succ h ih =>
    have hj : 2^h * Fintype.card (I ⊕ I) = m := by
      rw [← hs,Fintype.card_sum,pow_succ]; ring
    have hu := ih hj (Fintype.card I) (by rw [Fintype.card_sum]; omega)
      (copy S) (copy_size S hd) (merge F) (fun x ↦ auto_bound _ _ (hf _) (hf _))
      (fun x ↦ auto_balanced _ _ (hb _)) (copy_sparse he)
    calc
      _ ≤ 𝔼 T : Rows, (K * mean (Fintype.card I) (merge F) T)^(2^h) := by
        apply Finset.expect_le_expect
        intro T _
        rw [pow_succ',pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (square _ _ _) _
      _ = K^(2^h) * (𝔼 T : Rows, mean (Fintype.card I) (merge F) T ^ (2^h)) := by
        simp only [mul_pow,← Finset.mul_expect]
      _ ≤ K^(2^h) * (K^(2^h-1) * ((C/(2:ℝ)^a)^n * d^(m-a))) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by
        rw [← mul_assoc,← pow_add,pow_succ 2 h,show 2^h+(2^h-1) = 2^h*2-1 from by
          have : 0 < 2^h := by positivity
          omega]

theorem iterated (hG : Covers r G) (fit : Fit m a δ) (hr : m ≤ 2^r)
    (h : ℕ) (hs : 2^h * sz = m) (c : ℕ) (hc : c ≤ sz)
    (S : Sets) (hd : ∀ i, density (S i) = d)
    (F : (A) → G → ℝ) (hf : ∀ x z, |F x z| ≤ 1)
    (hb : ∀ x, Balanced r (F x)) (he : Sparse S F) :
    (𝔼 T : Rows, mean c F T ^ (2^h)) ≤ K^(2^h-1) * ((2/(2:ℝ)^a)^n * d^(m-a)) :=
  iterated_bound hG (estimate_two fit) hr h hs c hc S hd F hf hb he

end

/-! ## High moments on restricted sets of rows and bits -/

section

variable {n r a m : ℕ} {δ d C : ℝ} {I : Type} [Fintype I]
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "K" => (Fintype.card G : ℝ)

theorem moment_bound (fit : Estimate (2^r) a δ C) (hG : Covers r G) (R : Bits n → Prop)
    (f : Bits n → G → ℝ) (hf : ∀ x z, |f x z| ≤ 1)
    (hb : ∀ x, Balanced r (f x)) (hs : ∀ x, ¬ R x → ∀ z, f x z = 0) :
    (𝔼 T : Rows, (𝔼 x, f x (-binarySubsetSum T x)) ^ (2^r)) ≤
      K^(2^r-1) * ((C/(2:ℝ)^a)^n * (density R)^(2^r-a)) := by
  let F := fun x : Fin n → Unit → Bool ↦ f (singletonRow.symm x)
  have he : Sparse (fun _ : Unit ↦ R) F :=
    fun x hx ↦ hs (singletonRow.symm x) (fun h ↦ hx fun _ ↦ h)
  refine le_trans ?_ (iterated_bound hG fit le_rfl r (by rw [Fintype.card_unit,mul_one])
    0 (Nat.zero_le _) _ (fun _ ↦ rfl) F (fun _ ↦ hf _) (fun _ ↦ hb _) he)
  apply le_of_eq
  apply Finset.expect_congr rfl
  intro T _
  apply congrArg (· ^ (2^r))
  have hu := Fintype.expect_equiv singletonRow
    (fun x ↦ f x (-binarySubsetSum T x)) (fun w ↦ F w (image T 0 w)) (by
      intro x
      rw [image_singleton]
      rfl)
  rw [hu]
  unfold mean
  exact expect_same

theorem moment (fit : Fit (2^r) a δ) (hG : Covers r G) (R : Bits n → Prop)
    (f : Bits n → G → ℝ) (hf : ∀ x z, |f x z| ≤ 1)
    (hb : ∀ x, Balanced r (f x)) (hs : ∀ x, ¬ R x → ∀ z, f x z = 0) :
    (𝔼 T : Rows, (𝔼 x, f x (-binarySubsetSum T x)) ^ (2^r)) ≤
      K^(2^r-1) * ((2/(2:ℝ)^a)^n * (density R)^(2^r-a)) :=
  moment_bound (estimate_two fit) hG R f hf hb hs

variable {X : Type} [Fintype X]

theorem flag_square (p : Prop) : flag p ^ 2 = flag p := by unfold flag; split <;> simp

theorem masked_square (L : X → Prop) (F : X → ℝ) :
    (𝔼 x, flag (L x) * F x)^2 ≤ density L * (𝔼 x, flag (L x) * F x^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x ↦ flag (L x))
    (fun x ↦ flag (L x) * F x)
  simp only [← mul_assoc,← sq,mul_pow,flag_square] at h
  rw [density,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem masked_power (r : ℕ) (L : X → Prop) (F : X → ℝ) :
    (𝔼 x, flag (L x) * F x)^(2^r) ≤
      density L^(2^r-1) * (𝔼 x, flag (L x) * F x^(2^r)) := by
  induction r generalizing F with
  | zero => simp
  | succ r ih =>
    have hd := density_nonneg L
    rw [pow_succ',pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (masked_square L F) _).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (ih (fun x ↦ F x^2)) (by positivity :
      0 ≤ density L^(2^r))).trans ?_
    rw [← mul_assoc,← pow_add,show 2^r+(2^r-1) = 2*2^r-1 from by
      have : 0 < (2:ℕ)^r := by positivity
      omega]
    simp only [pow_mul,le_refl]

theorem supported (hr : 0 < r) (L : X → Prop) (F : X → ℝ)
    (hf : ∀ x, ¬L x → F x = 0) :
    |𝔼 x, F x|^(2^r) ≤ density L^(2^r-1) * (𝔼 x, F x^(2^r)) := by
  have hp (x) : flag (L x) * F x = F x := by
    by_cases hx : L x <;> simp [flag,hx,hf]
  have hh (x) : flag (L x) * F x^(2^r) = F x^(2^r) := by
    by_cases hx : L x <;> simp [flag,hx,hf]
  have h := masked_power r L F
  simp only [hp,hh] at h
  have hc (x : ℝ) : |x|^(2^r) = x^(2^r) := by
    rw [← Nat.succ_pred_eq_of_pos hr,pow_succ',pow_mul,pow_mul,sq_abs]
  rw [hc]
  exact h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSparse
