import FormalProof4FHE.LWE.GSWOneCircularFreshFactorsProducts

/-! # Mean square loss for a nonnegative expansion into products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProductLoss

/-! ## Bounding the loss of a product from below -/

section

variable {I J S : Type}

theorem more {a b p q e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 ≤ e) (h : p-q ≤ e) :
    a*p - b*q ≤ |a-b| * p + a*e := by
  rcases le_total a b with hh | hh
  · nlinarith only [mul_le_mul_of_nonneg_right hh hq,
      mul_nonneg (abs_nonneg (a-b)) hp,mul_le_mul_of_nonneg_left h ha]
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  nlinarith only [mul_le_mul_of_nonneg_left h hb,mul_le_mul_of_nonneg_right hh he]

theorem product [DecidableEq I] (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (U : Finset I) :
    (∏ i ∈ U, p i) - ∏ i ∈ U, q i ≤
      ∑ i ∈ U, |p i - q i| * ∏ j ∈ U.erase i, p j := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      Finset.erase_insert hi]
    refine (more (hp i) (hq i) (Finset.prod_nonneg (fun _ _ ↦ hp _))
      (Finset.prod_nonneg (fun _ _ ↦ hq _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ hp _)) ih).trans_eq ?_
    rw [Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl ?_
    apply Finset.sum_congr rfl
    intro j hj
    have hn : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    rw [Finset.erase_insert_of_ne hn,Finset.prod_insert
      (show i ∉ U.erase j from fun h ↦ hi (Finset.mem_of_mem_erase h))]
    exact mul_left_comm _ _ _

end

/-! ## The mean square of a weighted sum -/

section

variable {I J S : Type}

variable [Fintype I] [Fintype J] [Fintype S]

theorem weighted (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (x : J → ℝ) :
    (∑ j, w j * |x j|)^2 ≤ (∑ j, w j) * ∑ j, w j * (x j)^2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ ↦ hw _) (fun _ _ ↦ mul_nonneg (hw _) (sq_nonneg _)) ?_
  intro j _
  rw [mul_pow,sq_abs,sq (w j),mul_assoc]

theorem sum_bound (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (x : S → J → ℝ)
    (p : J → ℝ) {K B : ℝ} (hb : (∑ j, w j) ≤ B) (hk : 0 ≤ K)
    (hu : (∑ j, w j * p j) ≤ 1) (hx : ∀ j, (∑ s, (x s j)^2) ≤ K * p j) :
    (∑ s, (∑ j, w j * |x s j|)^2) ≤ B*K := by
  refine (Finset.sum_le_sum (fun s _ ↦ weighted w hw (x s))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine mul_le_mul hb ?_ (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw _) (sq_nonneg _))
      ((Finset.sum_nonneg fun _ _ ↦ hw _).trans hb)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu hk).trans_eq (mul_one K))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.mul_sum,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hx j) (hw _)

end

/-! ## One omitted factor in a nonnegative sum of products -/

section

variable {I J S : Type}

variable [Fintype I] [Fintype J] [Fintype S]
local notation "full" => (Finset.univ : Finset I)
local notation "width" => (Fintype.card I : ℝ)

variable [DecidableEq I]
variable (w : J → ℝ) (p : J → I → ℝ)

noncomputable def score := ∑ j, w j * ∏ i, p j i

noncomputable def omitAt (i : I) (j : J) := w j * ∏ r ∈ (full).erase i, p j r

def Load (B : ℝ) := ∀ i, (∑ j, omitAt w p i j) ≤ B

theorem mass (i : I) : (∑ j, omitAt w p i j * p j i) = score w p := by
  apply Finset.sum_congr rfl
  intro j _
  rw [omitAt,mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

omit [Fintype J] in
theorem positive (hw : ∀ j, 0 ≤ w j) (hp : ∀ j i, 0 ≤ p j i) (i : I) (j : J) :
    0 ≤ omitAt w p i j :=
  mul_nonneg (hw _) (Finset.prod_nonneg fun _ _ ↦ hp _ _)

noncomputable def movement (q : J → I → ℝ) (i : I) :=
  ∑ j, omitAt w p i j * |p j i - q j i|

theorem bound (hw : ∀ j, 0 ≤ w j) (hp : ∀ j i, 0 ≤ p j i)
    (q : J → I → ℝ) (hq : ∀ j i, 0 ≤ q j i) :
    max 0 (score w p - score w q) ≤ ∑ i, movement w p q i := by
  apply max_le
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (positive w p hw hp _ _) (abs_nonneg _)
  rw [score,score,← Finset.sum_sub_distrib]
  unfold movement
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left (product _ _ (hp j) (hq j) full) (hw j)).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [omitAt,← mul_assoc,mul_right_comm]

theorem movement_bound (hw : ∀ j, 0 ≤ w j) (hp : ∀ j i, 0 ≤ p j i)
    {K B : ℝ} (hk : 0 ≤ K) (hb : Load w p B) (hu : score w p ≤ 1)
    (q : S → J → I → ℝ)
    (hx : ∀ j i, (∑ s, (p j i - q s j i)^2) ≤ K * p j i) (i : I) :
    (∑ s, movement w p (q s) i ^ 2) ≤ B*K :=
  sum_bound (omitAt w p i) (positive w p hw hp i) (fun s j ↦ p j i - q s j i)
    (fun j ↦ p j i) (hb i) hk ((mass w p i).le.trans hu) (fun j ↦ hx j i)

theorem loss (hw : ∀ j, 0 ≤ w j) (hp : ∀ j i, 0 ≤ p j i)
    {K B : ℝ} (hk : 0 ≤ K) (hb : Load w p B) (hu : score w p ≤ 1)
    (q : S → J → I → ℝ) (hq : ∀ s j i, 0 ≤ q s j i)
    (hx : ∀ j i, (∑ s, (p j i - q s j i)^2) ≤ K * p j i) :
    (∑ s, (max 0 (score w p - score w (q s)))^2) ≤ width^2 * (B*K) := by
  have ht (s : S) : (max 0 (score w p - score w (q s)))^2 ≤
      width * ∑ i, movement w p (q s) i ^ 2 :=
    (pow_le_pow_left₀ (le_max_left _ _) (bound w p hw hp (q s) (hq s)) 2).trans
      (ColumnEnergy.square_sum _)
  refine (Finset.sum_le_sum fun s _ ↦ ht s).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum fun i _ ↦ movement_bound w p hw hp hk hb hu q hx i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end

end FormalProof4FHE.LWE.GSWOneCircular.ProductLoss
