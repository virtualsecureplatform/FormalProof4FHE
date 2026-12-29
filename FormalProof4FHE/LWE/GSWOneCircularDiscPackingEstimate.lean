import FormalProof4FHE.LWE.GSWOneCircularDiscPackingChoice

/-! # Products of retained phases at the auxiliary LWE dimensions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscPacking
open scoped ComplexConjugate
open DiscClip (Arc)
open PhasePacking (norm_average)
open PhasePacking (mixed row)

/-! ## Retaining the pointwise expense in the product estimate -/

section
variable {X G I : Type}
local notation "Pick" => G → I
local notation "W" => Finset G
local notation "n" => Fintype.card G
local notation "B" => G → I → ℝ

variable [Fintype G] [DecidableEq G]

noncomputable def weight (a : ℝ) (r : B) (u : Pick) (H : W) :=
  ∏ g, (if g ∈ H then 2/a else r g (u g))

theorem weight_nonneg {a : ℝ} (ha : 1 ≤ a) {r : B} (hr : ∀ g i, 0 ≤ r g i)
    (u : Pick) (H : W) : 0 ≤ weight a r u H := by
  apply Finset.prod_nonneg
  intro g _
  split
  · exact div_nonneg (by norm_num) (by linarith)
  · exact hr g _

theorem total (a : ℝ) (r : B) (u : Pick) :
    (∑ H : W, weight a r u H) = ∏ g, (2/a + r g (u g)) :=
  (PhaseTensor.expand (fun _ : G ↦ 2/a) (fun g ↦ r g (u g))).symm

theorem change {a : ℝ} (ha : 1 ≤ a) (r : B) (u : Pick) (H : W) :
    weight 1 r u H = a^H.card * weight a r u H := by
  have hp : 0 < a := by linarith
  unfold weight
  have he : a^H.card = ∏ g, (if g ∈ H then a else 1) := by
    rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]
  rw [he,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split
  · field_simp
  · simp

variable {v : X → G → I → ℂ} {R : X → G → I → ℝ}

theorem point {z : X × (G → I → ℂ)} (hz : Small v R z)
    {f : ℂ} (hf : ‖f‖ ≤ 1) (u : Pick) (H : W) :
    ‖row (mixed v z H) f u‖ ≤ weight 1 (R z.1) u H := by
  unfold row
  rw [norm_mul,norm_prod]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hf).trans ?_
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro g _
  unfold mixed
  split
  · simpa using two hz g (u g)
  · exact (hz g _).2.1

variable [Fintype I] [Nonempty I]
    {D m : ℕ} {z : Fin m → X × (G → I → ℂ)} (hz : Spaced v R D z)
    {f : Fin m → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1)
    {q a : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hd : 14 ≤ (D:ℝ)*q)
    (ha : 1 ≤ a) (hm : 0 < m)

include hz hf hq hu hd ha hm in
theorem piece (h : ℕ) {w : Pick → ℂ} (hw : ∀ u, ‖w u‖ ≤ 1) (H : W) :
    ‖𝔼 j, 𝔼 u, w u * row (mixed v (z j) H) (f j) u‖ ≤
      (𝔼 j, 𝔼 u, ‖w u‖ * (a^h * weight a (R (z j).1) u H)) +
      2^n * Real.sqrt (1/(m:ℝ) + q^h) := by
  have hh (j : Fin m) (u) : 0 ≤ weight a (R (z j).1) u H :=
    weight_nonneg ha (fun g i ↦ (norm_nonneg _).trans (hz.1 j g i).2.1) u H
  by_cases hl : H.card ≤ h
  · refine (norm_average _).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    refine Finset.expect_le_expect fun j _ ↦ (norm_average _).trans ?_
    refine Finset.expect_le_expect fun u _ ↦ ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((point (hz.1 j) (hf j) u H).trans ?_) (norm_nonneg _)
    rw [change ha]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hl) (hh j u)
  have hp : 0 < a := by linarith
  refine (decay hz hf hm hq hd H w hw).trans (le_add_of_nonneg_of_le ?_ ?_)
  · exact Finset.expect_nonneg fun j _ ↦ Finset.expect_nonneg fun u _ ↦
      mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (hh j u))
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add le_rfl
      (pow_le_pow_of_le_one hq hu (le_of_not_ge hl)))) (by positivity)

include hz hf hq hu hd ha hm in
theorem finite (h : ℕ) {w : Pick → ℂ} (hw : ∀ u, ‖w u‖ ≤ 1) :
    ‖𝔼 j, 𝔼 u, w u * row (v (z j).1) (f j) u‖ ≤
      (𝔼 j, 𝔼 u, ‖w u‖ * (a^h * ∏ g, (2/a + R (z j).1 g (u g)))) +
      PhaseTensor.totalCost n m h q := by
  simp only [PhaseTensor.rows v (z _) _ _,Finset.mul_sum,Finset.expect_sum_comm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun H _ ↦
    piece hz hf hq hu hd ha hm h hw H).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_finset,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow]
  simp only [← Finset.expect_sum_comm,← Finset.mul_sum,total,PhaseTensor.totalCost]
  norm_num

end

/-! ## The estimate after the hidden positions choose a label -/

section
open PhaseTensor (tags extra totalCost)
variable {X G I U : Type}
local notation "Batch" => X → G → I → ℂ
local notation "Pick" => G → I
local notation "Weight" => (G → I) → ℂ
local notation "n" => Fintype.card G
local notation "N" => Fintype.card I
local notation "Q" => Fintype.card U

variable [Fintype X] [Nonempty X] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype U] [Nonempty U]
    {φ : U → ℂ} {θ : ℝ} (hs : Arc φ θ)
    {x : X → G → I → U} (hx : Marginal x)
    {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    {q a : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hd : 14 ≤ (D:ℝ)*q)
    (ha : 1 ≤ a)

include hs hx hD hm hq hu hd ha in
theorem weighted (h : ℕ) {v : Batch} (hv : Select φ x v)
    {f : X → ℂ} (hf : ∀ t, ‖f t‖ ≤ 1) {w : Weight} (hw : ∀ u, ‖w u‖ ≤ 1) :
    ‖𝔼 t, 𝔼 u, w u * row (v t) (f t) u‖ ≤
      (𝔼 t, 𝔼 u, ‖w u‖ * (a^h * ∏ g, (2/a + radii θ Q v t g (u g)))) +
        extra n N D m h q := by
  refine transfer hs hx hv hD hm ?_ ?_ ?_ (fun z hz ↦
    finite hz (fun j ↦ hf (z j).1) hq hu hd ha hm h hw)
  · intro t
    refine (norm_average _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
    rw [norm_mul,row,norm_mul,norm_prod]
    refine (mul_le_of_le_one_left (by positivity) (hw u)).trans
      ((mul_le_of_le_one_left (by positivity) (hf t)).trans ?_)
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun g _ ↦ ?_
    rcases hv t g (u g) with h|h <;> simp [h,hs.unit]
  · unfold totalCost
    positivity
  intro t
  have ht := hs.nonneg
  have hh := (DiscClip.slack_range (Fintype.card_pos (α := U)) hs.lt.le).1
  have hp : 0 < a := by linarith
  refine Finset.expect_nonneg fun u _ ↦ mul_nonneg (norm_nonneg _)
    (mul_nonneg (by positivity) (Finset.prod_nonneg fun g _ ↦ ?_))
  unfold radii
  positivity

include hs hx hD hm hq hu hd ha in
theorem labeled (h : ℕ) {L : Type} [Fintype L] (tag : Pick → L) {v : L → Batch}
    (hv : ∀ l, Select φ x (v l)) {f : L → X → ℂ} (hf : ∀ l t, ‖f l t‖ ≤ 1) :
    ‖𝔼 t, 𝔼 u, row (v (tag u) t) (f (tag u) t) u‖ ≤
      a^h * (𝔼 t, 𝔼 u, ∏ g, (2/a + radii θ Q (v (tag u)) t g (u g))) +
        Fintype.card L * extra n N D m h q := by
  have he (t : X) (u : Pick) : row (v (tag u) t) (f (tag u) t) u =
      ∑ l, tags tag l u * row (v l t) (f l t) u := by
    simp [tags,ite_mul]
  simp only [he,Finset.expect_sum_comm]
  have hw (l : L) (u : Pick) : ‖tags tag l u‖ ≤ 1 := by unfold tags; split <;> simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (s := Finset.univ) fun l _ ↦
    weighted hs hx hD hm hq hu hd ha h (hv l) (hf l) (hw l)).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine le_of_eq (congrArg (· + _) ?_)
  rw [← Finset.expect_sum_comm,Finset.mul_expect]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  rw [← Finset.expect_sum_comm,Finset.mul_expect]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  simp [tags,apply_ite norm,ite_mul]

end

/-! ## The average product at the projected dimensions -/

section
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open PhaseBudget (Ready Fits lower scale labels combine many_tested many_terms power tiny)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open FreeSet (amount aux)
open PhaseTensor (totalCost)

variable (k : ℕ)
local notation "K" => (k+1)
local notation "d" => aux k
local notation "m" => amount k
local notation "b" => Nat.sqrt (k+1)
local notation "D" => (14*Nat.sqrt (k+1))
local notation "T" => ((k+1)^amount k)
local notation "q" => (1/(Nat.sqrt (k+1):ℝ))
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)

theorem apply {a : ℝ} {n : ℕ} (hk : Ready k a) (hn : Fits k n)
    {U : Type} [Fintype U] [Nonempty U] {φ : U → ℂ} {θ : ℝ} (hs : Arc φ θ)
    {J X : Type} [Fintype J] [Fintype X] [Nonempty X] (hl : Fintype.card J ≤ (2*n+1)^d)
    (tag : (Fin n → Fin (2*K^4)) → J)
    {x : X → Fin n → Fin (2*K^4) → U} (hx : Marginal x)
    {v : J → X → Fin n → Fin (2*K^4) → ℂ} (hv : ∀ j, Select φ x (v j))
    {f : J → X → ℂ} (hf : ∀ j t, ‖f j t‖ ≤ 1) :
    ‖𝔼 t, 𝔼 u, PhasePacking.row (v (tag u) t) (f (tag u) t) u‖ ≤
      ((K:ℕ):ℝ) * (𝔼 t, 𝔼 u, ∏ g,
        (2/a + radii θ (Fintype.card U) (v (tag u)) t g (u g))) + 3*β := by
  have hb := (lower (scale k hk).2).1
  have he : 1 ≤ (b:ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hq : q ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) he |>.trans (by norm_num)
  have hd : 14 ≤ ((D:ℕ):ℝ)*q := by
    push_cast
    have hp : (0:ℝ) < b := by linarith
    field_simp
    exact le_rfl
  have hr := labeled hs hx (show 0 < D by positivity) (show 0 < T^12 by positivity)
    (show 0 ≤ q by positivity) hq hd hk.2.2.1 (36*m) tag hv hf
  simp only [Fintype.card_fin] at hr
  refine hr.trans (add_le_add ?_ ?_)
  · have ha := hk.2.2.1
    have ht := hs.nonneg
    have hh := (DiscClip.slack_range (Fintype.card_pos (α := U)) hs.lt.le).1
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · simpa only [Nat.cast_add,Nat.cast_one] using hk.2.2.2
    refine Finset.expect_nonneg fun t _ ↦ Finset.expect_nonneg fun u _ ↦
      Finset.prod_nonneg fun g _ ↦ ?_
    unfold radii
    positivity
  obtain ⟨hm,hK⟩ := scale k hk
  obtain ⟨hb',hh,hc⟩ := lower hK
  unfold PhaseTensor.extra
  have ht : 1 ≤ ((K:ℕ):ℝ)^m := one_le_pow₀ (by exact_mod_cast Nat.succ_pos k)
  have hw : (Fintype.card J:ℝ) ≤ ((K:ℕ):ℝ)^m := by exact_mod_cast hl.trans (labels k hk.1 hn)
  refine (combine ht hw (many_tested hn.1 (by omega : 1 ≤ b) hh hm hk.2.1)
    (many_terms (power k hn) hc (Nat.succ_pos k)) (PhasePacking.fee_pos _ _ _ _)
    (by unfold totalCost; positivity)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa only [Nat.cast_add,Nat.cast_one] using tiny k hk.1

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscPacking
