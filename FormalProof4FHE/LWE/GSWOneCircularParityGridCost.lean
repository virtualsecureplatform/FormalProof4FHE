import FormalProof4FHE.LWE.GSWOneCircularParityGridTable

/-! # Bounded cost of the translated parity grid in the LWE reduction -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeBalance (sign sign_sq sign_xor walk)
open NativeShort (ratio)
open Parity (combine flipBy)

/-! ## Exact Hamming distance in terms of a single signed sum -/

section

variable {n d r : ℕ} {R : Type} [CommRing R]
local notation "Point" => Option (Fin d)
local notation "Slot" => Fin r → Option (Fin d)
local notation "Seed" => Bits d
local notation "Key" => Bits n

open NativeShort (dist)

theorem sign_word (p : Slot) (u : Seed) :
    sign (parity (List.ofFn p) (get u)) = ∏ i, sign (get u (p i)) := by
  induction r with
  | zero => simp [parity,sign]
  | succ r ih => rw [List.ofFn_succ,cons,sign_xor,ih,Fin.prod_univ_succ]

theorem sign_sum (u : Seed) :
    (∑ p : Slot, sign (parity (List.ofFn p) (get u))) = (1+walk u)^r := by
  have he := Fintype.prod_sum (κ := fun _ : Fin r ↦ Option (Fin d))
    (fun _ j ↦ sign (get u j))
  simp only [sign_word,← he,Fintype.sum_option,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem get_xor (u v : Seed) (i : Point) :
    get (combine u v) i = (get u i ^^ get v i) := by
  cases i <;> rfl

theorem parity_xor (u v : Seed) (w : List (Point)) :
    parity w (get (combine u v)) = (parity w (get u) ^^ parity w (get v)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [cons,cons,cons,get_xor,ih]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem count_changes (u v : Key) :
    2*(dist u v : ℝ) = ∑ i, (1 - sign (u i ^^ v i)) := by
  rw [NativeShort.dist,NativeShort.dif,← Finset.sum_boole,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases u i <;> cases v i <;> norm_num [sign]

variable (ι : Layout n d r)

theorem difference (l : Key) (u v : Seed) (i : Fin n) :
    (encode ι l u i ^^ encode ι l v i) = code ι (combine u v) i := by
  change ((code ι u i ^^ l i) ^^ (code ι v i ^^ l i)) = _
  rw [entry,entry,entry,parity_xor]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem distance (l : Key) (u v : Seed) :
    2*(dist (encode ι l u) (encode ι l v) : ℝ) =
      (d+1:ℝ)^r - (1+walk (combine u v))^r := by
  rw [count_changes]
  simp only [difference]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) (by
    intro i _ hi
    have hi' : i ∉ Set.range ι := by
      rintro ⟨j,rfl⟩
      exact hi (Finset.mem_map_of_mem _ (Finset.mem_univ _))
    simp [outside ι _ _ hi',sign]),Finset.sum_map]
  simp only [at_slot,Finset.sum_sub_distrib,sign_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_option,nsmul_eq_mul,mul_one,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]

end

/-! ## A logarithmic cost bound including coincident seeds -/

section

open Real (log)

theorem denominator {m x : ℝ} {r : ℕ} (hm : 0 < m) (hx : |x| ≤ m) (hr : 2 ≤ r) :
    (1 - x^2/m^2)*log (m^r) ≤ log (m^r - x^r + 2) := by
  have hm' : 0 < m^r := by positivity
  have ht : x^2 ≤ m^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy := (div_le_one (by positivity : 0 < m^2)).mpr ht
  have hy' : 0 ≤ x^2/m^2 := by positivity
  have ha : x^r ≤ x^2/m^2*m^r := by
    have h : x^r ≤ m^(r-2) * x^2 := by
      apply (le_abs_self _).trans
      rw [abs_pow,show |x|^r = |x|^(r-2) * |x|^2 by rw [← pow_add,Nat.sub_add_cancel hr],
        sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (sq_nonneg _)
    rw [show m^r = m^(r-2)*m^2 by rw [← pow_add,Nat.sub_add_cancel hr]]
    apply h.trans
    apply le_of_eq
    field_simp
  have hb : (1-x^2/m^2)*m^r + x^2/m^2*1 ≤ m^r - x^r + 2 := by linarith
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show m^r ∈ Set.Ioi (0:ℝ) from hm')
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from by norm_num)
    (sub_nonneg.mpr hy) hy' (by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero] at hc
  refine hc.trans (Real.log_le_log ?_ hb)
  rcases eq_or_lt_of_le hy with h|h
  · rw [h]
    norm_num
  have := sub_pos.mpr h
  positivity

theorem numerator {m : ℝ} (hm : 0 < m) (r : ℕ) :
    log ((m+1)^r) ≤ log (m^r) + r/m := by
  rw [Real.log_pow,Real.log_pow]
  have ht := Real.log_le_sub_one_of_pos (show 0 < (m+1)/m by positivity)
  rw [Real.log_div (by positivity) hm.ne',show (m+1)/m-1 = 1/m by field_simp; ring] at ht
  have he := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r)
  rw [← mul_div_assoc,mul_one] at he
  linarith

theorem logarithm {n d r t : ℕ} (hn : n < (d+2)^r) (hr : 2 ≤ r)
    {x : ℝ} (hx : |x| ≤ (d+1:ℝ)) (ht : 2*(t:ℝ) = (d+1:ℝ)^r - x^r) :
    log (ratio n t) ≤ r/(d+1:ℝ) + log ((d+1:ℝ)^r)/(d+1:ℝ)^2*x^2 := by
  have hl : (n+1:ℝ) ≤ (d+1+1:ℝ)^r := by
    exact_mod_cast (show n+1 ≤ (d+1+1)^r from hn)
  have ha := (Real.log_le_log (by positivity) hl).trans
    (numerator (show 0 < (d+1:ℝ) by positivity) r)
  have hb := denominator (by positivity) hx hr
  rw [← ht,show (2:ℝ)*t+2 = 2*(t+1) by ring] at hb
  rw [ratio,Real.log_div (by positivity) (by positivity)]
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith

end

/-! ## Uniform bound on the expected binary LWE reduction cost -/

section

open Real (log exp)
open NativeShort (dist price)

variable {n d r D : ℕ}
local notation "m" => (d+1:ℝ)
local notation "q" => (d+1:ℝ)^r
local notation "θ" => ((D:ℝ)*log ((d+1:ℝ)^r)/(d+1:ℝ)^2)

def Room (d r D : ℕ) := 4*(D:ℝ)*(r+log ((d+1:ℝ)^r)) ≤ d+1

theorem bounded_walk (u : Bits d) : |1+walk u| ≤ m := by
  have hs : |walk u| ≤ d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hh (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
    simp [hh]
  exact (abs_add_le _ _).trans (by rw [abs_one,add_comm 1]; gcongr)

theorem factor (hn : n < (d+2)^r) (hr : 2 ≤ r) (hp : Room d r D)
    (ι : Layout n d r) (l : Bits n) (u v : Bits d) :
    ratio n (dist (encode ι l u) (encode ι l v))^D ≤
      exp 1 * exp (θ*(1+walk (combine u v))^2) := by
  have hl := logarithm hn hr (bounded_walk _) (distance ι l u v)
  have hm : 0 < m := by positivity
  have hq : 0 ≤ log q := Real.log_nonneg (one_le_pow₀ (by simp))
  have hd : (D:ℝ) * ((r:ℝ)/m) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    unfold Room at hp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hq]
  rw [← Real.exp_add,← Real.log_le_iff_le_exp (by unfold NativeShort.ratio; positivity),Real.log_pow]
  apply (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
  rw [mul_add]
  exact add_le_add hd (le_of_eq (by ring))

theorem mean_exp (hp : Room d r D) :
    (𝔼 u : Bits d, exp (θ*(1+walk u)^2)) ≤ exp 1 := by
  have hm : 0 < m := by positivity
  have hq : 0 ≤ log q := Real.log_nonneg (one_le_pow₀ (by simp))
  have ht : 0 ≤ θ := by positivity
  have hx : m*θ ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < m^2)]
    unfold Room at hp
    have he : (D:ℝ)*log q ≤ m/4 := by
      nlinarith [show 0 ≤ (D:ℝ)*r by positivity]
    nlinarith [mul_le_mul_of_nonneg_left he hm.le]
  have hy : 0 < 1-2*d*θ := by nlinarith
  refine (NativeBalance.square_exp d θ 1 ht hy).trans (Real.exp_monotone ?_)
  rw [one_pow,← mul_div_assoc,div_le_iff₀ hy]
  nlinarith

theorem cost (hn : n < (d+2)^r) (hr : 2 ≤ r) (hp : Room d r D)
    (ι : Layout n d r) (l : Bits n) : price (encode ι l) D ≤ exp 2 := by
  unfold NativeShort.price
  refine Finset.expect_le (Finset.univ_nonempty) fun u _ ↦ ?_
  refine (Finset.expect_le_expect fun v _ ↦ factor hn hr hp ι l u v).trans ?_
  rw [← Finset.mul_expect,show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (Fintype.expect_equiv (flipBy u) _ (fun v ↦ exp (θ*(1+walk v)^2))
    (fun _ ↦ rfl)).le.trans (mean_exp hp)

end

end FormalProof4FHE.LWE.GSWOneCircular.ParityGrid
