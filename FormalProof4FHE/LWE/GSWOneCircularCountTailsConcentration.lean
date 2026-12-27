import FormalProof4FHE.LWE.GSWOneCircularInsideKeySecurity

/-! # Recovering binary overlap counts from low words -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.CountTails

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open NativeAux (combined mix)
open JointCompression (Close)
open FreshEntropy (reserve)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open HelperEntropy (padding high high_bound modulus_split)
open NativeHints (penalty)
open BoundedMoment
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open PairBalance (test)

open PairRaise (Pair standard inner Safe)

open InsideKey (counts countOn)

/-! ## Exponential moments of a uniform binary overlap -/

section

variable {J : Type} [Fintype J]
local notation "cube" => J → Bool

def hits (x c : cube) := ∑ i, (x i).toNat * (c i).toNat
def total (c : cube) := ∑ i, (c i).toNat
def balance (x c : cube) : ℤ := 2 * (hits x c : ℤ) - (total c : ℤ)

def entry (v b : Bool) : ℝ := if v then (if b then 1 else -1) else 0

theorem centered (x c : cube) :
    (balance x c : ℝ) = ∑ i, entry (c i) (x i) := by
  unfold balance hits total
  push_cast
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases c i <;> cases x i <;> norm_num [entry]

theorem coin (t : ℝ) (v : Bool) :
    (∑ b, Real.exp (t * entry v b)) ≤ 2 * Real.exp (t^2/2) := by
  rw [Fintype.sum_bool]
  cases v
  · simp only [entry,Bool.false_eq_true,↓reduceIte,mul_zero,Real.exp_zero]
    linarith [Real.add_one_le_exp (t^2/2),sq_nonneg t]
  have hh := Real.cosh_le_exp_half_sq t
  rw [Real.cosh_eq] at hh
  simp [entry]
  linarith

theorem moment (t : ℝ) (c : cube) :
    (𝔼 x, Real.exp (t * (balance x c : ℝ))) ≤
      Real.exp (Fintype.card J * (t^2/2)) := by
  classical
  let f := fun i b ↦ Real.exp (t * entry (c i) b)
  have he (x : cube) : Real.exp (t * (balance x c : ℝ)) = ∏ i, f i (x i) := by
    rw [centered,Finset.mul_sum,Real.exp_sum]
  simp only [he,Fintype.expect_eq_sum_div_card,← Fintype.prod_sum f]
  rw [div_le_iff₀ (by positivity),Real.exp_nat_mul]
  refine le_trans (b := ∏ _ : J, 2 * Real.exp (t^2/2))
    (Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun b _ ↦ (Real.exp_pos _).le)
      (fun i _ ↦ coin t (c i))) ?_
  simp [mul_pow,mul_comm]

def loss (L : ℕ) (x c : cube) : ℝ := if |balance x c| < (L:ℤ) then 0 else 1

theorem point (L : ℕ) (t : ℝ) (ht : 0 ≤ t) (x c : cube) :
    loss L x c ≤ (Real.exp (t * (balance x c : ℝ)) +
      Real.exp (-t * (balance x c : ℝ))) / Real.exp (t*L) := by
  unfold loss
  split
  · positivity
  next h =>
    rw [le_div_iff₀ (by positivity),one_mul]
    have hb : (L:ℝ) ≤ |(balance x c : ℝ)| := by exact_mod_cast le_of_not_gt h
    rcases le_total 0 (balance x c : ℝ) with hs|hs
    · rw [abs_of_nonneg hs] at hb
      exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb ht))
        (Real.exp_pos _).le
    rw [abs_of_nonpos hs] at hb
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left hb ht

end

/-! ## A simultaneous bound for any list of overlapping counts -/

section

variable {J : Type} [Fintype J]
local notation "cube" => J → Bool

theorem power_bound (p : ℕ) : Real.exp (-(p:ℝ)) ≤ (1/2:ℝ)^p := by
  have he : Real.exp (-(p:ℝ)) = (Real.exp (-1))^p := by
    rw [← Real.exp_nat_mul,mul_neg_one]
  rw [he,Real.exp_neg]
  exact pow_le_pow_left₀ (by positivity) (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 1])) _

theorem calc_exp {n p L : ℝ} (hp : 0 ≤ p) (hL : 0 < L) (h : 2*n*p ≤ L^2) :
    n * ((2*p/L)^2/2) - 2*p/L*L ≤ -p := by
  rw [div_mul_cancel₀ _ hL.ne']
  have ht : n * ((2*p/L)^2/2) ≤ p := by
    rw [div_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hp]
  linarith

theorem tail {p L : ℕ} (hL : 0 < L) (h : 2*Fintype.card J*p ≤ L^2) (c : cube) :
    (𝔼 x, loss L x c) ≤ 2 * (1/2:ℝ)^p := by
  let t : ℝ := 2*p/L
  have h1 (a : ℝ) (ha : a^2 = t^2) :
      (𝔼 x, Real.exp (a * (balance x c : ℝ))) / Real.exp (t*L) ≤ (1/2:ℝ)^p := by
    refine (div_le_div_of_nonneg_right (moment a c) (Real.exp_pos _).le).trans ?_
    rw [ha,← Real.exp_sub]
    exact (Real.exp_le_exp.mpr (calc_exp (by positivity) (by positivity) (by exact_mod_cast h))).trans
      (power_bound p)
  refine (Finset.expect_le_expect fun x _ ↦ point L t (by unfold t; positivity) x c).trans ?_
  rw [← Finset.expect_div,Finset.expect_add_distrib,add_div,two_mul]
  exact add_le_add (h1 t rfl) (h1 (-t) (neg_sq _))

theorem union {p L d : ℕ} (hL : 0 < L) (h : 2*Fintype.card J*p ≤ L^2)
    (C : Fin d → (cube)) :
    (𝔼 x, ∑ j, loss L x (C j)) ≤ d * (2 * (1/2:ℝ)^p) := by
  rw [Finset.expect_sum_comm]
  exact (Finset.sum_le_sum fun j _ ↦ tail hL h (C j)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

end

/-! ## Recovering a typical overlap from a modular linear form -/

section

variable {J : Type} [Fintype J] {d : ℕ}
local notation "cube" => J → Bool

def word (L : ℕ) (C : Fin d → (cube)) (x : cube) : Fin d → ZMod L :=
  fun j ↦ ∑ i, ((x i).toNat : ZMod L) * ((C j i).toNat : ZMod L)

theorem word_eq (L : ℕ) (C : Fin d → (cube)) (x : cube) (j : Fin d) :
    word L C x j = (hits x (C j) : ZMod L) := by
  simp [word,hits]

def Good (L : ℕ) (C : Fin d → (cube)) (x : cube) :=
  ∀ j, |balance x (C j)| < (L:ℤ)

theorem decode {L : ℕ} {C : Fin d → (cube)} {x y : cube}
    (hx : Good L C x) (hy : Good L C y) (he : word L C x = word L C y) (j : Fin d) :
    hits x (C j) = hits y (C j) := by
  have hh := congrFun he j
  rw [word_eq,word_eq,ZMod.natCast_eq_natCast_iff] at hh
  have ha := abs_lt.mp (hx j)
  have hb := abs_lt.mp (hy j)
  unfold balance at ha hb
  exact hh.eq_of_abs_lt (abs_lt.mpr (by omega))

noncomputable def pick (L : ℕ) (C : Fin d → (cube)) (a : Fin d → ZMod L) : cube :=
  if h : ∃ x, Good L C x ∧ word L C x = a then h.choose else fun _ ↦ false

theorem pick_eq {L : ℕ} {C : Fin d → (cube)} {x : cube} (hx : Good L C x) (j : Fin d) :
    hits (pick L C (word L C x)) (C j) = hits x (C j) := by
  have hh : ∃ y, Good L C y ∧ word L C y = word L C x := ⟨x,hx,rfl⟩
  rw [pick,dite_eq_left hh]
  exact decode hh.choose_spec.1 hx hh.choose_spec.2 j

theorem bad {L : ℕ} {C : Fin d → (cube)} {x : cube} (h : ¬Good L C x) :
    1 ≤ ∑ j, loss L x (C j) := by
  obtain ⟨j,hj⟩ := not_forall.mp h
  calc
    (1:ℝ) = loss L x (C j) := by rw [loss,ite_eq_right hj]
    _ ≤ ∑ i, loss L x (C i) := Finset.single_le_sum
      (f := fun i ↦ loss L x (C i)) (fun i _ ↦ by unfold loss; split <;> norm_num)
      (Finset.mem_univ j)

theorem compare {L p : ℕ} (C : Fin d → (cube)) (hL : 0 < L)
    (h : 2*Fintype.card J*p ≤ L^2)
    (f g : (cube) → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1)
    (he : ∀ x, Good L C x → f x = g x) :
    |(𝔼 x, f x) - (𝔼 x, g x)| ≤ 2 * (d * (2 * (1/2:ℝ)^p)) := by
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (union hL h C) (by norm_num : (0:ℝ) ≤ 2)))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  by_cases hx : Good L C x
  · simp only [he x hx,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ by unfold loss; split <;> norm_num)
  exact (abs_sub _ _).trans ((add_le_add (hf x) (hg x)).trans (by linarith [bad hx]))

end

end FormalProof4FHE.LWE.GSWOneCircular.CountTails
