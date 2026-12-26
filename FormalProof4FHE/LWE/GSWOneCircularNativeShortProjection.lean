import FormalProof4FHE.LWE.GSWOneCircularNativeShortWeights

/-! # Projection of a secret with bounded pairwise distance loss -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeShort
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

/-! ## An inverse weight bound for a pair of secrets -/

section

variable {n d : ℕ}
local notation "Words" => Bits n
local notation "Cube" => Fin d → Bin n
local notation "Seed" => Fin d → Bits n

def labels (C : Seed) (s : Words) : Cube := fun i ↦ tag s (C i)

theorem labels_pos (C : Seed) (s : Words) : 0 < weight (labels C s) :=
  Finset.prod_pos fun _ _ ↦ cap_pos _ _

noncomputable def pair (C : Seed) (s t : Words) :=
  if labels C s = labels C t then 1 / weight (labels C s) else 0

theorem pair_prod (C : Seed) (s t : Words) :
    pair C s t = ∏ i, hit s t (C i) := by
  simp only [pair,hit,labels,weight,one_div,Fintype.prod_ite_zero,Finset.prod_inv_distrib,
    funext_iff]

theorem pair_nn (C : Seed) (s t : Words) : 0 ≤ pair C s t := by
  rw [pair_prod]
  exact Finset.prod_nonneg fun _ _ ↦ hit_nn _ _ _

theorem pair_sum (d : ℕ) (s t : Words) (h : wt s = wt t) :
    (∑ C : Fin d → Words, pair C s t) ≤ ratio n (dist s t) ^ d := by
  simp only [pair_prod]
  rw [← Fintype.prod_sum (fun _ : Fin d ↦ hit s t),Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hit_nn _ _ _) (hit_sum s t h) _

noncomputable def marker (w : ℕ) (s : Words) (C : Seed) (y : Cube) : ℝ :=
  if wt s = w ∧ labels C s = y then 1 else 0

theorem marker_nn (w : ℕ) (s : Words) (C : Seed) (y : Cube) : 0 ≤ marker w s C y := by
  unfold marker
  split <;> simp

theorem marker_sum (w : ℕ) (s : Words) (C : Seed) (f : (Cube) → ℝ) :
    (∑ y, marker w s C y * f y) = if wt s = w then f (labels C s) else 0 := by
  by_cases h : wt s = w <;> simp [marker,h]

theorem marker_pair (w : ℕ) (s t : Words) (C : Seed) :
    (∑ y, marker w s C y * marker w t C y / weight y) =
      if wt s = w ∧ wt t = w then pair C s t else 0 := by
  simp_rw [mul_div_assoc]
  rw [marker_sum w s C (fun y ↦ marker w t C y / weight y)]
  by_cases hs : wt s = w <;> by_cases ht : wt t = w <;>
    simp [marker,hs,ht,pair,eq_comm,ite_div]

theorem marker_total (d w : ℕ) (s t : Words) :
    (∑ C : Fin d → Words, ∑ y, marker w s C y * marker w t C y / weight y) ≤
      ratio n (dist s t)^d := by
  simp only [marker_pair]
  by_cases h : wt s = w ∧ wt t = w
  · simpa only [ite_eq_left h] using pair_sum d s t (h.1.trans h.2.symm)
  simp only [ite_eq_right h,Finset.sum_const_zero]
  unfold ratio
  positivity

end

/-! ## A second moment for arbitrary secret distributions -/

section

variable {n d : ℕ}
local notation "Words" => Bits n
local notation "Cube" => Fin d → Bin n
local notation "Seed" => Fin d → Bits n

variable {I : Type} [Fintype I] (X : I → Bits n)

noncomputable def price (d : ℕ) := 𝔼 i, 𝔼 j, ratio n (dist (X i) (X j)) ^ d

theorem price_nn (d : ℕ) : 0 ≤ price X d := by
  exact Finset.expect_nonneg fun i _ ↦ Finset.expect_nonneg fun j _ ↦ by unfold ratio; positivity

noncomputable def massAt (w : ℕ) (C : Seed) (y : Cube) :=
  𝔼 i, marker w (X i) C y

theorem mass_zero (w : ℕ) (C : Seed) (y : Cube) (h : weight y = 0) : massAt X w C y = 0 := by
  apply Finset.expect_eq_zero
  intro i _
  unfold marker
  split
  next ht => exact False.elim ((labels_pos C (X i)).ne' (ht.2.symm ▸ h))
  exact rfl

theorem quadratic (d w : ℕ) :
    (∑ C : Fin d → Words, ∑ y, massAt X w C y ^ 2 / weight y) ≤ price X d := by
  simp only [massAt,sq,Fintype.expect_mul_expect,Finset.expect_div,← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun i _ ↦ Finset.expect_le_expect fun j _ ↦
    marker_total d w (X i) (X j)

theorem mass_dot (w : ℕ) (C : Seed) (g : (Cube) → ℝ) :
    (∑ y, massAt X w C y * g y) = 𝔼 i, if wt (X i) = w then g (labels C (X i)) else 0 := by
  simp only [massAt,Finset.expect_mul,← Finset.expect_sum_comm,marker_sum]

theorem mass_square (w : ℕ) (C : Seed) (g : (Cube) → ℝ) :
    (∑ y, massAt X w C y * g y)^2 ≤
      (∑ y, massAt X w C y ^ 2 / weight y) * ∑ y, weight y * g y ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun y _ ↦ div_nonneg (sq_nonneg _) (weight_nn y))
    (fun y _ ↦ mul_nonneg (weight_nn y) (sq_nonneg _)) ?_
  intro y _
  by_cases h : weight y = 0
  · simp [mass_zero X w C y h]
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ h]

theorem total_square (w : ℕ) (g : (Seed) → (Cube) → ℝ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ C, (∑ y, weight y * g C y ^ 2) ≤ e) :
    (∑ C, ∑ y, massAt X w C y * g C y) ^ 2 ≤
      price X d * (((2:ℝ)^n) ^ d * e) := by
  have hm (C : Seed) : 0 ≤ ∑ y, massAt X w C y ^ 2 / weight y :=
    Finset.sum_nonneg (fun y _ ↦ div_nonneg (sq_nonneg _) (weight_nn y))
  refine le_trans (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun C _ ↦ hm C) (fun _ _ ↦ he) (fun C _ ↦ (mass_square X w C (g C)).trans
      (mul_le_mul_of_nonneg_left (h C) (hm C)))) ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (quadratic X d w) (by positivity)

end

/-! ## Changing from shifted binary secrets to a short projection -/

section

variable {n d : ℕ}
local notation "Words" => Bits n
local notation "Cube" => Fin d → Bin n
local notation "Seed" => Fin d → Bits n
local notation "NatRow" => Fin d → ℕ

variable {I : Type} [Fintype I] (X : I → Bits n)
variable {R : Type} [CommRing R]
local notation "Row" => Fin d → R
local notation "Test" => (Fin d → Bits n) → (Fin d → R) → ℝ

noncomputable def factor (n d : ℕ) : ℝ := (wid n / 2^n) ^ d

theorem factor_nn (n d : ℕ) : 0 ≤ factor n d := by
  have := wid_pos n
  unfold factor
  positivity

def mat (C : Seed) : Matrix (Fin n) (Fin d) R := Matrix.of fun i j ↦ binaryEmbed (C j) i

def project (s : Words) (C : Seed) : Row := binaryEmbed s ᵥ* mat C

theorem project_formula (s : Words) (C : Seed) (j : Fin d) :
    (project s C j : R) = overlap s (C j) := by
  change (∑ i, (binaryEmbed s i:R) * binaryEmbed (C j) i) = _
  simp only [overlap,Nat.cast_sum,Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  cases hs : s i <;> cases hc : C j i <;> simp [binaryEmbed,hs,hc]

def decode (w : ℕ) (C : Seed) (a : NatRow) : Row :=
  fun j ↦ (offset w (C j) : R) - a j

theorem projected (s : Words) (C : Seed) :
    (decode (wt s) C (vals (labels C s)) : Row) = project s C := by
  funext j
  rw [project_formula]
  simp [decode,vals,labels,offset_eq]

theorem decode_bump (w : ℕ) (C : Seed) (a : NatRow) (u : Bits d) :
    (decode w C (bump a u) : Row) = decode w C a - binaryEmbed u := by
  funext j
  simp only [decode,bump,Nat.cast_add,Pi.sub_apply,← sub_sub]
  cases h : u j <;> simp [h,binaryEmbed]

theorem weight_square (w : ℕ) (g : Test) {e : ℝ}
    (he : ∀ (C : Seed) (z : Row), (𝔼 u : Bits d, g C (z - binaryEmbed u) ^ 2) ≤ e)
    (C : Seed) :
    (∑ y : Cube, weight y * g C (decode w C (vals y)) ^ 2) ≤ wid n ^ d * e := by
  apply tensor n d (fun a ↦ g C (decode w C a)^2) (fun _ ↦ sq_nonneg _)
  intro a
  simp_rw [decode_bump]
  exact he C _

theorem expected (w : ℕ) (g : Test) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ (C : Seed) (z : Row), (𝔼 u : Bits d, g C (z - binaryEmbed u) ^ 2) ≤ e) :
    (𝔼 C : Seed, 𝔼 i, if wt (X i) = w then g C (project (X i) C) else 0)^2 ≤
      price X d * (factor n d * e) := by
  have hm (C : Seed) : (𝔼 i, if wt (X i) = w then g C (project (X i) C) else 0) =
      ∑ y, massAt X w C y * g C (decode w C (vals y)) := by
    rw [mass_dot X w C (fun y ↦ g C (decode w C (vals y)))]
    apply Finset.expect_congr rfl
    intro i _
    split
    next hw => rw [← hw, projected]
    exact rfl
  have hw := wid_pos n
  have hs := total_square X w (fun C y ↦ g C (decode w C (vals y)))
    (show 0 ≤ wid n ^ d * e by positivity) (weight_square w g h)
  simp_rw [hm]
  rw [Fintype.expect_eq_sum_div_card,div_pow]
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans_eq ?_
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
    factor,div_pow]
  field_simp

theorem bound (g : Test) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ (C : Seed) (z : Row), (𝔼 u : Bits d, g C (z - binaryEmbed u) ^ 2) ≤ e) :
    (𝔼 C : Seed, 𝔼 i, g C (project (X i) C)) ≤
      (n+1:ℝ) * Real.sqrt (price X d * (factor n d * e)) := by
  let t (w : ℕ) (C : Seed) (i : I) := if wt (X i) = w then g C (project (X i) C) else 0
  have hm (C : Seed) (i : I) : g C (project (X i) C) =
      ∑ w ∈ Finset.range (n+1), t w C i := by
    simp only [t,Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (wt_le (X i))))]
  simp_rw [hm,Finset.expect_sum_comm]
  have hc := Finset.sum_le_card_nsmul (Finset.range (n+1)) (fun w ↦ 𝔼 C, 𝔼 i, t w C i)
    _ (fun w _ ↦ Real.le_sqrt_of_sq_le (expected X w g he h))
  simpa only [Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using hc

end

/-! ## A uniform constant for the projection factor at native parameters -/

section

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

theorem central (m : ℕ) : (m+1) * m.centralBinom^2 ≤ 16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : (m+2) * (2 * (2*m+1))^2 ≤ (m+1)^2 * 16 * (m+1) := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (m+1)^2 by positivity)
    calc
      _ = (m+2) * ((m+1) * (m+1).centralBinom)^2 := by ring
      _ = (m+2) * (2 * (2*m+1))^2 * m.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ,mul_pow,mul_assoc]
      _ ≤ ((m+1)^2 * 16 * (m+1)) * m.centralBinom^2 := Nat.mul_le_mul_right _ hs
      _ = (m+1)^2 * 16 * ((m+1)*m.centralBinom^2) := by ring
      _ ≤ (m+1)^2 * 16 * 16^m := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem even_factor (m d a : ℕ) (h : d^2 ≤ a^2 * (m+1)) :
    factor (2*m) d ≤ Real.exp (4*a) := by
  have hp : d * m.centralBinom ≤ a * 2^(2*m) := by
    apply (pow_le_pow_iff_left₀ (by omega : 0 ≤ d * m.centralBinom)
      (Nat.zero_le (a * 2^(2*m))) (show 2 ≠ 0 by decide)).mp
    rw [mul_pow,mul_pow]
    calc
      _ ≤ a^2 * (m+1) * m.centralBinom^2 := Nat.mul_le_mul_right _ h
      _ = a^2 * ((m+1) * m.centralBinom^2) := by ring
      _ ≤ a^2 * 16^m := Nat.mul_le_mul_left _ (central m)
      _ = _ := by rw [pow_mul,← pow_mul,mul_comm m 2,pow_mul]; norm_num
  let z := (4:ℝ) * m.centralBinom / 2^(2*m)
  have hz : (d:ℝ) * z ≤ 4*a := by
    have he : (d:ℝ) * m.centralBinom ≤ (a:ℝ) * 2^(2*m) := by exact_mod_cast hp
    unfold z
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hw : wid (2*m) / 2^(2*m) = z+1 := by
    unfold wid z
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),← Nat.centralBinom_eq_two_mul_choose]
    field_simp
    ring
  rw [factor,hw]
  refine (pow_le_pow_left₀ (by unfold z; positivity) (Real.add_one_le_exp z) d).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_monotone hz

theorem factor_le (k : ℕ) (hk : 9 ≤ k) {d : ℕ} (hd : d ≤ dimension (atRoot k)) :
    factor (dimension k) d ≤ Real.exp 1944 := by
  rw [size_eq]
  have h : d ^ 2 ≤ 486^2 * ((k+1)^5 + 1) := by
    refine (Nat.pow_le_pow_left (hd.trans (NativeInterior.scale_bound k hk)) 2).trans ?_
    have ht : k.sqrt^2 ≤ k+1 := by rw [sq]; exact (Nat.sqrt_le k).trans (Nat.le_succ k)
    calc
      _ = 486^2 * (k+1)^4 * k.sqrt^2 := by ring
      _ ≤ 486^2 * (k+1)^4 * (k+1) := Nat.mul_le_mul_left _ ht
      _ ≤ _ := by nlinarith
  simpa only [Nat.cast_ofNat,show (4:ℝ)*486 = 1944 by norm_num] using even_factor _ _ _ h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeShort
