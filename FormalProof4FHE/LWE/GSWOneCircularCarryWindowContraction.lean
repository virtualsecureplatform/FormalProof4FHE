import FormalProof4FHE.LWE.GSWOneCircularHelperEntropySplit
import FormalProof4FHE.LWE.GSWOneCircularPrediction

/-! # Contraction of the signed average on nonzero mask differences -/

open scoped BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.CarryWindow

open Prediction (Bits)

/-! ## A sign change for every nonzero increment in a dyadic window -/

section

abbrev Digit (g : ℕ) := ZMod (2^(g+1))
abbrev Words (n g : ℕ) := Fin n → Digit g

def half (g : ℕ) : Digit g := (2:Digit g)^g

section

variable {n g : ℕ}
local notation "R" => Digit g
local notation "H" => half g

theorem twice (g : ℕ) : half g + half g = 0 := by
  unfold half
  rw [← mul_two,← pow_succ,show (2:Digit g) = ↑(2:ℕ) by simp,← Nat.cast_pow]
  exact ZMod.natCast_self (2^(g+1))

theorem multiple (a : R) (ha : a ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 2^g ∧ t • a = H := by
  obtain ⟨b,m,hm,hb⟩ := Nat.exists_eq_two_pow_mul_odd ((ZMod.val_ne_zero a).mpr ha)
  have h : b ≤ g := by
    have hl : 2^b < 2^(g+1) := (Nat.le_mul_of_pos_right _ hm.pos).trans_lt
      (hb ▸ a.val_lt)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl)
  refine ⟨2^(g-b),by positivity,Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _),?_⟩
  have he : a = ↑(2^b*m : ℕ) := by rw [← hb,ZMod.natCast_zmod_val]
  rw [he,nsmul_eq_mul,← Nat.cast_mul,← mul_assoc,← pow_add,Nat.sub_add_cancel h]
  obtain ⟨r,rfl⟩ := hm
  rw [mul_add,mul_one,← mul_assoc,← pow_succ,Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,zero_add]
  simp [half]

def Anti (f : R → ℝ) := ∀ a, f (a+H) = -f a

def kernel (g : ℕ) (a : Digit g) : ℝ :=
  (if a = 0 then 1 else 0) - (if a = half g then 1 else 0)

theorem kernel_anti (g : ℕ) : Anti (kernel g) := by
  intro a
  have he : a + half g = 0 ↔ a = half g := by
    constructor
    · intro h
      exact add_right_cancel (h.trans (twice g).symm)
    rintro rfl
    exact twice g
  simp only [kernel,he,add_eq_right,neg_sub]

theorem kernel_abs (g : ℕ) (a : Digit g) : |kernel g a| ≤ 1 := by
  unfold kernel
  split_ifs <;> norm_num

end

end

/-! ## Averaging several equal increments with independent secret bits -/

section

variable {n g : ℕ}
local notation "R" => Digit g
local notation "W" => Words n g
local notation "S" => Bits n
local notation "N" => Fin n

def rest (x : W) (V : Finset N) (s : S) : R :=
  ∑ i ∈ Vᶜ, if s i then x i else 0

def value (x : W) (s : S) := rest x ∅ s

theorem rest_add (x : W) (V : Finset N) (s : S) (i : N) (hi : i ∉ V) :
    rest x V s = rest x (insert i V) s + if s i then x i else 0 := by
  have he : Vᶜ = insert i (insert i V)ᶜ := by
    ext j
    by_cases hj : j = i <;> simp [hj,hi]
  unfold rest
  rw [he,Finset.sum_insert (by simp),add_comm]

theorem rest_toggle (x : W) (V : Finset N) (s : S) (i : N) :
    rest x (insert i V) (Prediction.toggle i s) = rest x (insert i V) s := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h : j ≠ i := fun he ↦ (Finset.mem_compl.mp hj) (he.symm ▸ Finset.mem_insert_self _ _)
  simp [Prediction.toggle,h]

theorem split (x : W) (V : Finset N) (i : N) (hi : i ∉ V) (F : R → ℝ) :
    (𝔼 s, F (rest x V s)) =
      𝔼 s, ((F (rest x (insert i V) s) + F (rest x (insert i V) s + x i))/2) := by
  let f := fun s ↦ F (rest x V s)
  have hc : (𝔼 s, f (Prediction.toggle i s)) = 𝔼 s, f s :=
    Fintype.expect_equiv (Prediction.toggle i) _ f (fun _ ↦ rfl)
  calc
    _ = 𝔼 s, ((f s + f (Prediction.toggle i s))/2) := by
      simp only [div_eq_mul_inv,← Finset.expect_mul,Finset.expect_add_distrib,hc]
      unfold f
      ring
    _ = _ := by
      refine Finset.expect_congr rfl fun s _ ↦ ?_
      unfold f
      rw [rest_add x V _ i hi,rest_add x V _ i hi,rest_toggle]
      cases hs : s i <;> simp [Prediction.toggle,hs,add_comm]

end

/-! ## Contraction for arbitrary nonzero increments in one window -/

section

variable {n g : ℕ}
local notation "R" => Digit g
local notation "H" => half g

noncomputable def normSq (f : R → ℝ) := ∑ a, f a ^ 2
noncomputable def step (f : R → ℝ) (a : R) (b : R) := (f b + f (b+a))/2
noncomputable def diff (f : R → ℝ) (a : R) (b : R) := f b - f (b+a)

theorem nn (f : R → ℝ) : 0 ≤ normSq f := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem translated_sum (f : R → ℝ) (a : R) : (∑ b, f (b+a)^2) = normSq f :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ ↦ rfl)

theorem identity (f : R → ℝ) (a : R) :
    4 * normSq (step f a) + normSq (diff f a) = 4 * normSq f := by
  calc
    _ = 2 * (normSq f + ∑ b, f (b+a)^2) := by
      unfold normSq
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      unfold step diff
      ring
    _ = _ := by rw [translated_sum]; ring

theorem path {f : R → ℝ} (hf : Anti f) {a : R} {t : ℕ} (ht : t • a = H) (b : R) :
    4 * f b ^ 2 ≤ (t:ℝ) * ∑ i ∈ Finset.range t, diff f a (b + i • a) ^ 2 := by
  let F := fun i : ℕ ↦ f (b + i • a)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
    (fun _ ↦ (1:ℝ)) (fun i ↦ F i - F (i+1))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    Finset.sum_range_sub'] at hh
  simp only [F,zero_smul,add_zero,ht,hf b] at hh
  rw [show 4*f b ^ 2 = (f b - -f b)^2 by ring]
  refine hh.trans_eq ?_
  simp only [diff,add_smul,one_smul,add_assoc]

theorem walk {f : R → ℝ} (hf : Anti f) {a : R} (ha : a ≠ 0) :
    4 * normSq f ≤ ((2^g:ℕ):ℝ)^2 * normSq (diff f a) := by
  obtain ⟨t,_,ht,he⟩ := multiple a ha
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ path hf he b)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm] at hh
  simp only [translated_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc] at hh
  refine hh.trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ht |> fun h ↦ mul_self_le_mul_self (by positivity) h) (nn _)

def length (g : ℕ) := (2^g)^2

noncomputable def base (g : ℕ) : ℝ := 1 + 1/(length g:ℝ)

theorem contract {f : R → ℝ} (hf : Anti f) {a : R} (ha : a ≠ 0) :
    base g * normSq (step f a) ≤ normSq f := by
  have h := walk hf ha
  have he := identity f a
  have hx : normSq (step f a) ≤ normSq f := by linarith [nn (diff f a)]
  unfold base length
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul,← le_sub_iff_add_le',
    div_le_iff₀ (by positivity),Nat.cast_pow]
  nlinarith [mul_le_mul_of_nonneg_left he.le (sq_nonneg ((2^g:ℕ):ℝ)),
    mul_le_mul_of_nonneg_left he.ge (sq_nonneg ((2^g:ℕ):ℝ))]

end

/-! ## A single estimate for all differing coordinates -/

section

variable {n g : ℕ}
local notation "R" => Digit g
local notation "W" => Words n g
local notation "S" => Bits n
local notation "N" => Fin n
local notation "H" => half g

theorem anti_step {f : R → ℝ} (h : Anti f) (a : R) : Anti (step f a) := by
  intro b
  rw [step,step,add_right_comm b H a,h b,h (b+a)]
  ring

theorem base_ge (g : ℕ) : 1 ≤ base g := le_add_of_nonneg_right (by positivity)

theorem base_power (g : ℕ) : (2:ℝ) ≤ base g ^ length g := by
  have hp : 0 < (length g:ℝ) := by unfold length; positivity
  refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ (1:ℝ)/length g by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) (length g))
  rw [mul_one_div_cancel hp.ne']
  norm_num

theorem weighted (x : W) (V U : Finset N) (hu : Disjoint U V) (hx : ∀ i ∈ U, x i ≠ 0)
    (f : R → ℝ) (hf : Anti f) :
    base g ^ U.card * (𝔼 s, f (rest x V s))^2 ≤ normSq f := by
  induction U using Finset.induction_on generalizing V f with
  | empty =>
    rw [Finset.card_empty,pow_zero,one_mul]
    refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
    exact Finset.expect_le Finset.univ_nonempty fun s _ ↦
      Finset.single_le_sum (f := fun a ↦ f a ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (rest x V s))
  | @insert i U hi ih =>
    have hv : i ∉ V := Finset.disjoint_left.mp hu (Finset.mem_insert_self _ _)
    have hm : Disjoint U (insert i V) := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      rcases Finset.mem_insert.mp hj' with rfl|hv'
      · exact hi hj
      exact Finset.disjoint_left.mp hu (Finset.mem_insert_of_mem hj) hv'
    have he := ih (insert i V) hm (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)) _
      (anti_step hf (x i))
    rw [Finset.card_insert_of_notMem hi,pow_succ',mul_assoc,split x V i hv]
    exact (mul_le_mul_of_nonneg_left he ((by norm_num : (0:ℝ) ≤ 1).trans (base_ge g))).trans
      (contract hf (hx i (Finset.mem_insert_self _ _)))

theorem kernel_norm (g : ℕ) : normSq (kernel g) ≤ 2 := by
  calc
    _ ≤ ∑ a : Digit g, ((if a = 0 then (1:ℝ) else 0) + (if a = half g then 1 else 0)) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      unfold kernel
      split_ifs <;> norm_num
    _ = _ := by simp [Finset.sum_add_distrib]; norm_num

def distance (x y : W) := (Finset.univ.filter (fun i ↦ x i ≠ y i)).card

theorem sub (x y : W) (s : S) : value (x-y) s = value x s - value y s := by
  unfold value rest
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases s i <;> simp

theorem raw (x y : W) :
    base g ^ distance x y * (𝔼 s, kernel g (value x s - value y s))^2 ≤ 2 := by
  simp_rw [← sub]
  refine (weighted (x-y) ∅ (Finset.univ.filter (fun i ↦ x i ≠ y i)) (by simp) ?_
    _ (kernel_anti g)).trans (kernel_norm g)
  intro i hi
  exact sub_ne_zero.mpr (Finset.mem_filter.mp hi).2

end

end FormalProof4FHE.LWE.GSWOneCircular.CarryWindow
