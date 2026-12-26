import FormalProof4FHE.LWE.GSWOneCircularWordRectanglePhase

/-! # Character bounds for signed sums of rectangles -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WordRectangle

open Finset
open WalshMachine (series series_bound)
open WalshWindow (direction rescale unit shift_distance moments series_average shifted_moments)
open WalshProduct (product_mean norm_mean)

/-! ## A probability or a contraction at every coordinate -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {n l t a h u r : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "Mask" => Fin n → G
local notation "Fn" => (Fin n → G) → ℝ
local notation "Box" => Fin n → G → ℝ
local notation "Fee" => (1/2:ℝ)^u

theorem by_count (v p : Fin n → ℝ) {s c : ℝ}
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, v i ≤ p i) (hu : ∀ i, p i ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hd : ∀ i, s ≤ p i → v i ≤ c*p i) (hn : r + t ≤ n) :
    (∏ i, v i) ≤ s^r + c^t * ∏ i, p i := by
  let P := fun i ↦ p i < s
  have hcard := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ,Fintype.card_fin] at hcard
  have h0 (i) := (hv i).trans (hp i)
  by_cases hh : r ≤ #(filter P univ)
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (pow_nonneg hc _) (prod_nonneg fun i _ ↦ h0 i))
    calc
      _ ≤ ∏ i, (if P i then s else 1) := by
        apply prod_le_prod₀ (fun _ _ ↦ hv _)
        intro i _
        split
        next hi => exact (hp i).trans (le_of_lt hi)
        exact (hp i).trans (hu i)
      _ ≤ s^r := by
        rw [← prod_filter,prod_const]
        exact pow_le_pow_of_le_one hs hs' hh
  refine le_add_of_nonneg_of_le (pow_nonneg hs _) ?_
  calc
    _ ≤ ∏ i, (if ¬P i then c else 1)*p i := by
      apply prod_le_prod₀ (fun _ _ ↦ hv _)
      intro i _
      split
      next hi => exact hd i (le_of_not_gt hi)
      rw [one_mul]
      exact hp i
    _ ≤ c^t * ∏ i, p i := by
      rw [prod_mul_distrib,← prod_filter,prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc hc' (by omega))
        (prod_nonneg fun i _ ↦ h0 i)

noncomputable def response (χ : Dual) (f : Fn) :=
  𝔼 x, (f x:ℂ) * χ (∑ i, x i)

def tile (g : Box) (x : Mask) := ∏ i, g i (x i)

theorem response_tile (χ : Dual) (g : Box) :
    response χ (tile g) = ∏ i, pulse χ (g i) := by
  have he (x : Mask) : χ (∑ i, x i) = ∏ i, χ (x i) := by
    induction (univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,χ.map_add_eq_mul,ih]
  simp only [response,tile,Complex.ofReal_prod,he,← Finset.prod_mul_distrib]
  exact product_mean (fun i y ↦ (g i y:ℂ) * χ y)

theorem single (χ : Dual) (ho : l < addOrderOf χ) (hl : 4*2^a ≤ l)
    (hn : r + 8*l^2*u ≤ n) (g : Box) (hg : ∀ i x, 0 ≤ g i x) (hu : ∀ i x, g i x ≤ 1) :
    ‖response χ (tile g)‖ ≤ (1/2:ℝ)^(a*r) + Fee * 𝔼 x, tile g x := by
  have hp : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hq : 4/(l:ℝ) ≤ (1/2:ℝ)^a := by
    rw [one_div,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hl
  rw [response_tile,norm_prod,pow_mul]
  unfold tile
  rw [product_mean g]
  have hm (i) := pulse_le χ (g i) (hg i)
  have hc := ratio_mem hp
  refine (by_count _ _ (s := (1/2:ℝ)^a) (c := ratio l)
    (fun _ ↦ norm_nonneg _) hm (fun _ ↦ expect_le univ_nonempty (fun _ _ ↦ hu _ _))
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hc.1 hc.2
    (fun i h ↦ shrink χ ho hp _ (hg i) (hu i) (hq.trans h)) hn).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun i _ ↦ Finset.expect_nonneg fun _ _ ↦ hg i _))
  exact WalshMachine.decay (by positivity : 0 < 8*l^2) le_rfl

end

/-! ## Signed sums of products and the total transcript budget -/

section

variable {G : Type} [AddCommGroup G] [Fintype G] {n l a b u r : ℕ}
local notation "Dual" => AddChar G ℂ
local notation "Fn" => (Fin n → G) → ℝ
local notation "Box" => Fin n → G → ℝ
local notation "Fee" => (1/2:ℝ)^u

/-- A signed sum of products of single-word functions. Its total coefficient
budget is B and its pointwise sum with absolute coefficients is at most one. -/
def Form {X : Type} (B : ℝ) (f : (Fin n → X) → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (g : I → Fin n → X → ℝ),
    (∀ a i x, 0 ≤ g a i x) ∧ (∀ a i x, g a i x ≤ 1) ∧
    (∑ a, |c a|) ≤ B ∧ (∀ x : Fin n → X, ∑ a, |c a| * ∏ i, g a i (x i) ≤ 1) ∧
    ∀ x, f x = ∑ a, c a * ∏ i, g a i (x i)

theorem expand {I : Type} [Fintype I] (χ : Dual) (c : I → ℝ) (g : I → Box) :
    response χ (fun x ↦ ∑ a, c a * tile (g a) x) =
      ∑ a, (c a:ℂ) * response χ (tile (g a)) := by
  simp only [response,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc,
    Finset.expect_sum_comm,← Finset.mul_expect]

theorem bound (χ : Dual) (ho : l < addOrderOf χ) (hl : 4*2^a ≤ l)
    (hn : r + 8*l^2*u ≤ n) {B : ℝ} {f : Fn} (hf : Form B f) :
    ‖response χ f‖ ≤ B * (1/2:ℝ)^(a*r) + Fee := by
  obtain ⟨I,hI,c,g,hg,hu,hb,ht,he⟩ := hf
  have ha : (∑ i, |c i| * (𝔼 x, tile (g i) x)) ≤ 1 := by
    simp_rw [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    exact Finset.expect_le univ_nonempty fun x _ ↦ ht x
  change ∀ x, f x = ∑ i, c i * tile (g i) x at he
  rw [funext he,expand χ c g]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, |c i| * ((1/2:ℝ)^(a*r) + Fee * 𝔼 x, tile (g i) x) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (single χ ho hl hn _ (hg i) (hu i)) (abs_nonneg _)
    _ = (∑ i, |c i|) * (1/2:ℝ)^(a*r) + Fee * ∑ i, |c i| * (𝔼 x, tile (g i) x) := by
      rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
      (mul_le_of_le_one_right (by positivity) ha)

theorem decay (χ : Dual) (ho : l < addOrderOf χ) (hl : 4*2^a ≤ l)
    (hn : r + 8*l^2*u ≤ n) (hb : b + u ≤ a*r) {f : Fn} (hf : Form (2^b) f) :
    ‖response χ f‖ ≤ 2 * Fee := by
  refine (bound χ ho hl hn hf).trans ?_
  rw [two_mul]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) hb) (by positivity : (0:ℝ) ≤ 2^b)).trans_eq ?_
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

end

end FormalProof4FHE.LWE.GSWOneCircular.WordRectangle
