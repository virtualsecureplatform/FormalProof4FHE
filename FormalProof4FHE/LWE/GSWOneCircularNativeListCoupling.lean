import FormalProof4FHE.LWE.GSWOneCircularNativeListSecurity

/-! # Quadratic tables with almost uniform marginals -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeList
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeSketch (residual centered deviation total)
open NativeFixedBody (fixed uniform test)
open GSWQuadraticPreimageGSW

/-! ## A four-entry table with almost uniform marginals -/

section

variable (h : ℕ)

abbrev Tape (r : ℕ) := Fin r × Fin r × Bool

def other (i j : Fin h) := if h ≤ i.val+j.val then i.val+j.val-h else h+(i.val+j.val)

def draw (x y : Bool) (z : Tape h) :=
  if z.2.2 = x then z.1.val + z.2.1.val + (if x = y then 0 else 1)
  else other h z.1 z.2.1

theorem lt (x y : Bool) (z : Tape h) : draw h x y z < 2*h := by
  unfold draw other
  split_ifs <;> omega

theorem square (z : Tape h) :
    draw h false false z + draw h true true z + 1 =
      draw h false true z + draw h true false z := by
  rcases z with ⟨i,j,b⟩
  cases b <;> simp [draw] <;> omega

variable [NeZero h]

theorem paired (F : ℕ → ℝ) (i : Fin h) :
    (𝔼 j : Fin h, (F (i.val+j.val) + F (other h i j))) =
      (𝔼 j : Fin h, (F j.val + F (h+j.val))) := by
  refine Fintype.expect_equiv (Equiv.addLeft i) _ _ fun j ↦ ?_
  rw [Equiv.coe_addLeft,Fin.val_add_eq_ite,other]
  split
  · rename_i he
    rw [Nat.add_sub_of_le he,add_comm]
  rfl

omit [NeZero h] in
theorem boundary (F : ℕ → ℝ) (i : Fin h) :
    (𝔼 j : Fin h, (F (i.val+j.val+1) - F (i.val+j.val))) = (F (h+i.val)-F i.val) / h := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun j ↦ F (i.val+j+1) - F (i.val+j))]
  have he := Finset.sum_range_sub (fun j ↦ F (i.val+j)) h
  simpa only [Nat.add_zero,← Nat.add_assoc,Nat.add_comm i.val h] using
    congrArg (· / (h:ℝ)) he

noncomputable def density (x y : Bool) (u : ℕ) : ℝ :=
  if x = y then 1 else if u < h then 1-1/(h:ℝ) else 1+1/(h:ℝ)

theorem point_mean (x y : Bool) (F : ℕ → ℝ) (i : Fin h) :
    (𝔼 j : Fin h, 𝔼 b, F (draw h x y (i,j,b))) =
      ((𝔼 j : Fin h, (F j.val + F (h+j.val))) +
        if x = y then 0 else (F (h+i.val)-F i.val) / h) / 2 := by
  simp_rw [NativeColumn.fair_coin x]
  rw [← Finset.expect_div,← paired h F i]
  by_cases he : x = y
  · simp [draw,he]
  rw [ite_eq_right he,← boundary,← Finset.expect_add_distrib]
  congr 1
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  simp [draw,he]
  ring

omit [NeZero h] in
theorem halves (F : ℕ → ℝ) :
    (𝔼 u : Fin (2*h), F u.val) = (𝔼 i : Fin h, (F i.val + F (h+i.val))) / 2 := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range (fun i ↦ F (h+i))]
  rw [two_mul h,Finset.sum_range_add,Nat.cast_add,← two_mul]
  ring

theorem distribution (x y : Bool) (F : ℕ → ℝ) :
    (𝔼 z : Tape h, F (draw h x y z)) =
      𝔼 u : Fin (2*h), density h x y u.val * F u.val := by
  rw [NativePad.avg_prod]
  simp_rw [NativePad.avg_prod,point_mean]
  rw [halves h (fun j ↦ density h x y j * F j),← Finset.expect_div,
    Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_add_distrib]
  congr 1
  refine Finset.expect_congr rfl fun i _ ↦ ?_
  by_cases he : x = y
  · simp [density,he]
  simp [density,he,i.isLt]
  ring

end

/-! ## Correcting every marginal at inverse-square cost -/

section

variable (h : ℕ)

noncomputable def weight (x y : Bool) (z : Tape h) : ℝ :=
  (density h x y (draw h x y z))⁻¹

def digit (x y : Bool) (z : Tape h) : Fin (2*h) := ⟨draw h x y z,lt h x y z⟩

theorem positive (hh : 2 ≤ h) (x y : Bool) (j : ℕ) : 0 < density h x y j := by
  have ht : (1:ℝ) < h := by exact_mod_cast hh
  unfold density
  split_ifs <;> first | positivity | exact sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ)<h)).mpr ht)

theorem nonnegative (hh : 2 ≤ h) (x y : Bool) (z : Tape h) :
    0 ≤ weight h x y z :=
  le_of_lt (inv_pos.mpr (positive h hh x y _))

variable [NeZero h]

theorem corrected (hh : 2 ≤ h) (x y : Bool) (F : Fin (2*h) → ℝ) :
    (𝔼 u, F u) = 𝔼 z, weight h x y z * F (digit h x y z) := by
  let G := fun j ↦ F (Fin.ofNat (2*h) j)
  have hg (z : Tape h) : F (digit h x y z) = G (draw h x y z) := by
    unfold G
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (lt h x y z)).symm
  simp_rw [hg,weight]
  rw [distribution h x y (fun j ↦ (density h x y j)⁻¹ * G j)]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  rw [mul_inv_cancel_left₀ (positive h hh x y u.val).ne']
  simp [G]

theorem normalized (hh : 2 ≤ h) (x y : Bool) :
    (𝔼 z, weight h x y z) = 1 := by
  simpa only [Finset.expect_const Finset.univ_nonempty,mul_one] using
    (corrected h hh x y (fun _ ↦ 1)).symm

theorem estimate_pair (hh : 2 ≤ h) (x y : Bool) :
    (𝔼 z, weight h x y z ^ 2) ≤ 1 + 2/(h:ℝ)^2 := by
  simp only [weight]
  rw [distribution h x y (fun j ↦ (density h x y j)⁻¹ ^ 2)]
  have hmul (j : ℕ) : density h x y j * (density h x y j)⁻¹ ^ 2 =
      (density h x y j)⁻¹ := by
    rw [sq,mul_inv_cancel_left₀ (positive h hh x y j).ne']
  simp_rw [hmul]
  rw [halves h (fun j ↦ (density h x y j)⁻¹)]
  have hx : (1:ℝ) < h := by exact_mod_cast hh
  have hy : (2:ℝ) ≤ h := by exact_mod_cast hh
  by_cases he : x = y
  · simp [density,he,Finset.expect_const Finset.univ_nonempty]
    linarith [show 0 ≤ 2/(h:ℝ)^2 from by positivity]
  have aux (j : Fin h) :
      (density h x y j.val)⁻¹ + (density h x y (h+j.val))⁻¹ =
        2 * ((h:ℝ)^2 / ((h:ℝ)^2-1)) := by
    simp only [density,ite_eq_right he,ite_eq_left j.isLt,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
    have h₁ : (h:ℝ)^2-1 ≠ 0 := by nlinarith
    have h₂ : (h:ℝ)-1 ≠ 0 := by linarith
    field_simp
    ring
  simp_rw [aux]
  rw [Finset.expect_const Finset.univ_nonempty,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have ht : 0 < (h:ℝ)^2-1 := by nlinarith
  field_simp
  nlinarith

end

/-! ## An exact uniform law for a table of many pairs -/

section

variable {J : Type} [Fintype J] [DecidableEq J]

def sample (h : ℕ) (a b : J → Bool) (z : J → Tape h) : J → Fin (2*h) :=
  fun j ↦ digit h (a j) (b j) (z j)

noncomputable def weights (h : ℕ) (a b : J → Bool) (z : J → Tape h) :=
  ∏ j, weight h (a j) (b j) (z j)

omit [DecidableEq J] in
theorem weights_nonneg {h : ℕ} (hh : 2 ≤ h) (a b : J → Bool) (z : J → Tape h) :
    0 ≤ weights h a b z :=
  Finset.prod_nonneg fun _ _ ↦ nonnegative _ hh _ _ _

theorem exact_law {h : ℕ} (hh : 2 ≤ h) (a b : J → Bool) (F : (J → Fin (2*h)) → ℝ) :
    (𝔼 y, F y) = 𝔼 z, weights h a b z * F (sample h a b z) := by
  let : NeZero h := ⟨by omega⟩
  exact tuple (fun j ↦ weight h (a j) (b j)) (fun j ↦ digit h (a j) (b j))
    (fun j ↦ corrected h hh (a j) (b j)) F

theorem weights_one {h : ℕ} (hh : 2 ≤ h) (a b : J → Bool) :
    (𝔼 z, weights h a b z) = 1 := by
  let : NeZero h := ⟨by omega⟩
  simpa only [Finset.expect_const Finset.univ_nonempty,mul_one] using
    (exact_law hh a b (fun _ ↦ 1)).symm

theorem rate {h m r : ℕ} (hh : 2 ≤ h) (hr : 4 * m ≤ r * h^2) :
    (1+2/(h:ℝ)^2)^m ≤ (2:ℝ)^r := by
  have h₁ : (4:ℝ) * m ≤ r * (h:ℝ)^2 := by exact_mod_cast hr
  have h₂ : (m:ℝ) * (2/(h:ℝ)^2) ≤ (r:ℝ) * (1/2:ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at ht
  have hl : (1/2:ℝ) ≤ Real.log 2 := by norm_num at ht; linarith
  rw [add_comm]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m).trans ?_
  rw [← Real.exp_nat_mul]
  conv_rhs => rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (h₂.trans (mul_le_mul_of_nonneg_left hl (by positivity)))

theorem weights_two {h r : ℕ} (hh : 2 ≤ h) (hr : 4 * Fintype.card J ≤ r * h^2)
    (a b : J → Bool) : (𝔼 z, weights h a b z ^ 2) ≤ (2:ℝ)^r := by
  let : NeZero h := ⟨by omega⟩
  exact (cost (fun j ↦ weight h (a j) (b j)) (fun j ↦ estimate_pair h hh (a j) (b j))).trans
    (rate hh hr)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeList
