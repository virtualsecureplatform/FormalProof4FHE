import FormalProof4FHE.LWE.GSWOneCircularNativeShortDistance

/-! # Comparing the binomial weights with a shifted binary secret -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeShort
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

/-! ## Decomposing binomial weights into intervals -/

section

variable {n : ℕ}

noncomputable def step (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (n.choose (j+1) : ℝ) - n.choose j

theorem step_nn (n : ℕ) {j : ℕ} (h : j ∈ Finset.range (n/2+1)) : 0 ≤ step n j := by
  cases j with
  | zero => simp [step]
  | succ j =>
    rw [Finset.mem_range] at h
    rw [step]
    exact sub_nonneg.mpr (Nat.cast_le.mpr (Nat.choose_le_succ_of_lt_half_left (by omega)))

theorem total_step (n r : ℕ) : ∑ j ∈ Finset.range (r+1), step n j = (n.choose r : ℝ) := by
  induction r with
  | zero => simp [step]
  | succ r h => rw [Finset.sum_range_succ,h,step]; ring

theorem layers (n i : ℕ) : (n.choose i : ℝ) =
    ∑ j ∈ Finset.range (n/2+1), if i ∈ Finset.Icc j (n-j) then step n j else 0 := by
  by_cases hi : i ≤ n
  · let r := min i (n-i)
    have h : ((Finset.range (n/2+1)).filter (fun j ↦ i ∈ Finset.Icc j (n-j))) =
        Finset.range (r+1) := by
      ext j
      simp only [r,Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter,h,total_step]
    by_cases ha : i ≤ n-i
    · rw [show r = i from min_eq_left ha]
    rw [show r = n-i from min_eq_right (by omega),Nat.choose_symm hi]
  have h (j : ℕ) : i ∉ Finset.Icc j (n-j) := by rw [Finset.mem_Icc]; omega
  simp [h,Nat.choose_eq_zero_of_lt (not_le.mp hi)]

theorem mass (n : ℕ) :
    ∑ j ∈ Finset.range (n/2+1), step n j * ((Finset.Icc j (n-j)).card : ℝ) = 2^n := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n)
  rw [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat] at h
  simp_rw [layers n] at h
  rw [Finset.sum_comm] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  have h : ((Finset.range (n+1)).filter (fun i ↦ i ∈ Finset.Icc j (n-j))) =
      Finset.Icc j (n-j) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter,h,Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem layer_upper (a : Bin n) :
    cap a ≤ 2 * ∑ j ∈ Finset.range (n/2+1),
      if a.val ∈ Finset.Icc (j/2) ((n-j)/2) then step n j else 0 := by
  have hb (i : ℕ) (hi : i/2 = a.val) :
      (n.choose i:ℝ) ≤ ∑ j ∈ Finset.range (n/2+1),
        if a.val ∈ Finset.Icc (j/2) ((n-j)/2) then step n j else 0 := by
    rw [layers]
    apply Finset.sum_le_sum
    intro j hj
    split
    next h =>
      rw [Finset.mem_Icc] at h
      rw [ite_eq_left (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
    split
    · exact step_nn n hj
    exact le_rfl
  exact mul_le_mul_of_nonneg_left (max_le (hb _ (by omega)) (hb _ (by omega))) (by norm_num)

end

/-! ## Controlling the weight of every neighboring pair of offsets -/

section

variable {n : ℕ}

theorem interval (f : ℕ → ℝ) {e : ℝ} (h : ∀ i, 0 ≤ f i) (hp : ∀ i, f i + f (i+1) ≤ 2*e)
    (a b : ℕ) (hab : a ≤ b) :
    2 * (∑ i ∈ Finset.Icc a b, f i) ≤ (2 * ((Finset.Icc a b).card : ℝ) + 2) * e := by
  have hs := Finset.sum_le_sum (s := Finset.Icc a b) (fun i _ ↦ hp i)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hs
  have hd := Finset.sum_Ico_sub f (hab.trans (Nat.le_succ _))
  rw [Nat.succ_eq_add_one,Finset.Ico_add_one_right_eq_Icc,Finset.sum_sub_distrib] at hd
  linarith only [hs,hd,h (b+1),hp a,h (a+1)]

theorem layer_sum (f : ℕ → ℝ) {e : ℝ} (h : ∀ i, 0 ≤ f i)
    (hp : ∀ i, f i + f (i+1) ≤ 2*e) {j : ℕ} (hj : j ∈ Finset.range (n/2+1)) :
    (∑ a : Bin n, 2 * (if a.val ∈ Finset.Icc (j/2) ((n-j)/2) then step n j else 0) * f a) ≤
      (step n j * ((Finset.Icc j (n-j)).card : ℝ) + 4 * step n j) * e := by
  have he : 0 ≤ e := by linarith [hp 0,h 0,h 1]
  have hn := Finset.mem_range.mp hj
  have hc : 2 * ((Finset.Icc (j/2) ((n-j)/2)).card : ℝ) + 2 ≤
      ((Finset.Icc j (n-j)).card : ℝ) + 4 := by
    exact_mod_cast (show 2 * (Finset.Icc (j/2) ((n-j)/2)).card + 2 ≤
      (Finset.Icc j (n-j)).card + 4 by rw [Nat.card_Icc,Nat.card_Icc]; omega)
  have hi := (interval f h hp (j/2) ((n-j)/2) (by omega)).trans
    (mul_le_mul_of_nonneg_right hc he)
  have ht : ((Finset.range (n+1)).filter
      (fun i ↦ i ∈ Finset.Icc (j/2) ((n-j)/2))) = Finset.Icc (j/2) ((n-j)/2) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    omega
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hi (step_nn n hj))
    (le_of_eq (by ring)))
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    2 * (if i ∈ Finset.Icc (j/2) ((n-j)/2) then step n j else 0) * f i)]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,← Finset.sum_filter,ht,
    ← Finset.mul_sum]
  exact le_of_eq (by ring)

noncomputable def wid (n : ℕ) : ℝ := 2^n + 4 * n.choose (n/2)

theorem wid_pos (n : ℕ) : 0 < wid n := by unfold wid; positivity

theorem one_bound (n : ℕ) (f : ℕ → ℝ) {e : ℝ} (h : ∀ i, 0 ≤ f i)
    (hp : ∀ i, f i + f (i+1) ≤ 2*e) :
    (∑ a : Bin n, cap a * f a) ≤ wid n * e := by
  refine le_trans (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
    (layer_upper a) (h a)) ?_
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun _ hj ↦ layer_sum f h hp hj) ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,mass,total_step]
  exact le_rfl

end

/-! ## Products of binned weights against translates of the binary cube -/

section

variable {n d : ℕ}
local notation "Cube" => Fin d → Bin n
local notation "NatRow" => Fin d → ℕ

def put {α : Type} (x : α) (u : Fin d → α) : Fin (d+1) → α :=
  Fin.cons (α := fun _ ↦ α) x u

theorem split_sum {α : Type} [Fintype α] (f : (Fin (d+1) → α) → ℝ) :
    (∑ v, f v) = ∑ x : α, ∑ u : Fin d → α, f (put x u) := by
  rw [← Fintype.sum_prod_type' (fun i u ↦ f (put i u))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ α)) _ _ (fun _ ↦ rfl)).symm

def bump (a : NatRow) (u : Bits d) : NatRow := fun i ↦ a i + (u i).toNat

theorem bump_put (j : ℕ) (a : NatRow) (b : Bool) (u : Bits d) :
    bump (put j a) (put b u) = put (j+b.toNat) (bump a u) := by
  funext i
  cases i using Fin.cases <;> simp [put,bump]

theorem average_put (j : ℕ) (a : NatRow) (f : (Fin (d+1) → ℕ) → ℝ) :
    (𝔼 u : Bits d, (f (put j (bump a u)) + f (put (j+1) (bump a u)))) =
      2 * 𝔼 u : Bits (d+1), f (bump (put j a) u) := by
  simp only [Fintype.expect_eq_sum_div_card,Finset.sum_add_distrib]
  rw [split_sum (fun u ↦ f (bump (put j a) u)),Fintype.sum_bool]
  simp only [bump_put,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Bits,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,pow_succ,Nat.cast_mul]
  field_simp
  ring

noncomputable def weight (y : Cube) := ∏ j, cap (y j)

theorem weight_nn (y : Cube) : 0 ≤ weight y :=
  Finset.prod_nonneg fun _ _ ↦ cap_nn _

theorem weight_put (i : Bin n) (y : Cube) : weight (put i y) = cap i * weight y := by
  simp [weight,Fin.prod_univ_succ,put]

def vals (y : Cube) : NatRow := fun i ↦ (y i).val

theorem vals_put (i : Bin n) (y : Cube) : vals (put i y) = put i.val (vals y) := by
  funext j
  cases j using Fin.cases <;> simp [put,vals]

theorem tensor (n d : ℕ) (f : (Fin d → ℕ) → ℝ) {e : ℝ}
    (h : ∀ a, 0 ≤ f a) (hp : ∀ a, (𝔼 u : Bits d, f (bump a u)) ≤ e) :
    (∑ y : Fin d → Bin n, weight y * f (vals y)) ≤ wid n ^ d * e := by
  induction d generalizing e with
  | zero =>
    have ht : ∀ a : Fin 0 → ℕ, a = 0 := fun _ ↦ Subsingleton.elim _ _
    have hv (u : Bits 0) : bump 0 u = (0 : Fin 0 → ℕ) := ht _
    have hx := hp 0
    rw [Fintype.sum_unique]
    simp only [hv,Finset.expect_const Finset.univ_nonempty] at hx
    simp only [weight,Finset.univ_eq_empty,Finset.prod_empty,one_mul,pow_zero]
    exact (congrArg f (ht _)).le.trans hx
  | succ d ih =>
    let g (i : ℕ) := ∑ y : Fin d → Bin n, weight y * f (put i (vals y))
    have hg (i) : 0 ≤ g i := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (weight_nn _) (h _)
    have hh (i) : g i + g (i+1) ≤ 2 * (wid n ^ d * e) := by
      have he := ih (fun a ↦ f (put i a) + f (put (i+1) a)) (e := 2*e)
        (fun _ ↦ add_nonneg (h _) (h _)) (fun a ↦ (average_put i a f).le.trans
          (mul_le_mul_of_nonneg_left (hp _) (by norm_num)))
      unfold g
      rw [← Finset.sum_add_distrib]
      simp only [← mul_add]
      exact he.trans_eq (by ring)
    rw [split_sum,pow_succ]
    simp_rw [weight_put,vals_put,mul_assoc,← Finset.mul_sum]
    exact (one_bound n g hg hh).trans_eq (by ring)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeShort
