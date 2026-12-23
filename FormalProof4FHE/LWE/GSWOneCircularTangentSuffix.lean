import FormalProof4FHE.LWE.GSWOneCircularTangentDigit

/-! # Binary LWE simulation of the initial digit comparisons with a uniform suffix -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Digit.Suffix
open Recycle Restriction Extrapolate

variable {q d h : ℕ} [NeZero q] (hh : h ≤ d)

def layout : Fin h ⊕ Fin (d-h) ≃ Fin d :=
  (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hh)))

def index (u : Fin (d-h)) : Fin d := ⟨u.val, by omega⟩

theorem left (i : Fin h) : (layout hh (.inl i)).val = d-h+i.val := by
  simp [layout]

theorem right (i : Fin (d-h)) : layout hh (.inr i) = index hh i := by
  ext
  simp [layout, index]

omit [NeZero q] in
theorem full (w : Vec q d) : pack (Prefix.splitAt (le_refl d)) 0 w = w := by
  funext i
  have he : Prefix.splitAt (le_refl d) (.inl i) = i := by
    ext
    simp [Prefix.splitAt]
  change Sum.elim w (0 : Vec q (d-d)) ((Prefix.splitAt (le_refl d)).symm i) = w i
  have hs : (Prefix.splitAt (le_refl d)).symm i = .inl i := by
    apply (Prefix.splitAt (le_refl d)).injective
    rw [Equiv.apply_symm_apply, he]
  rw [hs]
  rfl

def front (u : Fin (d-h)) (b : ZMod q) (y : Vec q (d-h)) :=
  layer (u.val+1) y + point u b

omit [NeZero q] in
theorem split_vector (u : Fin (d-h)) (b : ZMod q) (x : Vec q h) (y : Vec q (d-h)) :
    layer ((index hh u).val+1) (join (layout hh) (ZMod q) (x,y)) + point (index hh u) b =
      pack (layout hh) (front u b y) x := by
  funext i
  obtain ⟨v,rfl⟩ := (layout hh).surjective i
  cases v with
  | inl i =>
    have hn : ¬ (layout hh (.inl i)).val < (index hh u).val + 1 := by
      rw [left]; unfold index; simp; omega
    have he : layout hh (.inl i) ≠ index hh u := by rw [← right hh]; simp
    simp [layer, hn, point, he, pack, join]
  | inr i =>
    have he : (layout hh (.inr i) = index hh u) = (i = u) := by rw [← right hh]; simp
    have hv : (layout hh (.inr i)).val = i.val := by rw [right]; rfl
    simp only [layer, Pi.add_apply, point, he, hv, pack, front, join,
      Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr]
    rfl

variable (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
local notation "F" => response a (Prefix.splitAt (le_refl d)) χ K 0
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "S" => LearningWithErrors.distr (binary h (d.choose 2) χ)
local notation "U" => LearningWithErrors.uniformDistr (binary h (d.choose 2) χ)

def trial (u : Fin (d-h)) (b : ZMod q) :=
  Color.mix fun y ↦ Tangent.test a (layout hh) K (front u b y)

theorem law (u : Fin (d-h)) (b : ZMod q) :
    delta S U (trial hh a K u b) =
      branch F (index hh u) b - score ($ᵗ Raw) K := by
  rw [trial, Color.mix_delta]
  simp_rw [average_eq]
  unfold average value
  simp_rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  congr 1
  rw [Finset.expect_comm, branch]
  let E := join (layout hh) (ZMod q)
  let G := fun w ↦ F (layer ((index hh u).val+1) w + point (index hh u) b)
  have he : (𝔼 w, G w) = 𝔼 p, G (E p) :=
    (Fintype.expect_equiv E _ _ fun _ ↦ rfl).symm
  rw [show (𝔼 w, F (layer ((index hh u).val+1) w + point (index hh u) b)) = _ from he,
    ← Finset.univ_product_univ, Finset.expect_product]
  simp only [G, E, response, mul_zero, add_zero, full, split_vector]

variable [NeZero (d-h)]

noncomputable def difference (u : Fin (d-h)) :=
  branch F (index hh u) 1 - branch F (index hh u) 0

def test := Color.mix fun u : Fin (d-h) ↦
  square S U (signed 0 (trial hh a K u 1) (trial hh a K u 0))

noncomputable def cost := LearningWithErrors.realAdvantage
  (binary h (d.choose 2) χ) (test hh a χ K)

theorem energy :
    (𝔼 u, (difference hh a χ K u)^2) = 8 * cost hh a χ K := by
  have he : delta S U (test hh a χ K) = (𝔼 u, (difference hh a χ K u)^2) / 8 := by
    rw [test, Color.mix_delta]
    simp_rw [square_delta, delta_signed, law, sub_sub_sub_cancel_right, pow_zero, one_mul,
      difference, Fintype.expect_eq_sum_div_card]
    simp only [div_pow, ← Finset.sum_div]
    ring
  have hn : 0 ≤ 𝔼 u, (difference hh a χ K u)^2 :=
    Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  rw [cost, advantage_eq_boolDistAdvantage]
  change _ = 8 * |delta S U (test hh a χ K)|
  rw [he, abs_of_nonneg (by positivity)]
  ring

theorem mass :
    (∑ u, |difference hh a χ K u|)^2 ≤ ((d-h : ℕ) : ℝ)^2 * (8 * cost hh a χ K) := by
  have he := mean_square fun u ↦ |difference hh a χ K u|
  simp only [sq_abs] at he
  have hn : 0 < ((d-h : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (d-h)
  rw [energy, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_pow,
    div_le_iff₀ (by positivity)] at he
  rwa [mul_comm]

omit [NeZero (d-h)] in
theorem keep (k : ℕ) :
    let f := fun j u ↦
      branch (response a (Prefix.splitAt (le_refl d)) χ K j) u 1 -
      branch (response a (Prefix.splitAt (le_refl d)) χ K j) u 0
    gap a (Prefix.splitAt (le_refl d)) χ K k - (∑ u, difference hh a χ K u) =
      (∑ u : Fin d with d-h ≤ u.val, f 0 u) +
      ∑ j ∈ Finset.range k, ∑ u, f (j+1) u := by
  intro f
  have he : (∑ u, difference hh a χ K u) = ∑ u : Fin d with u.val < d-h, f 0 u := by
    refine Finset.sum_bij (fun u _ ↦ index hh u) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩
    · intro u _ v _ huv
      exact Fin.ext (congrArg (fun i : Fin d ↦ i.val) huv)
    · intro u hu
      exact ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
    · intros; rfl
  have ht := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin d ↦ u.val < d-h) (f 0)
  simp only [not_lt] at ht
  change (∑ j ∈ Finset.range (k+1), ∑ u, f j u) - _ = _
  rw [Finset.sum_range_succ', he, ← ht]
  abel

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {width : ℕ → ℕ} (fit : ∀ k, width k ≤ dimension k)
  [∀ k, NeZero (dimension k - width k)] (D : ∀ k, ViewObserver k)

noncomputable def expense (k : ℕ) :=
  cost (fit k) (cutoff k) (narrow k) (High.observer Slot.full D k)

noncomputable def early (k : ℕ) :=
  difference (fit k) (cutoff k) (narrow k) (High.observer Slot.full D k)

theorem early_decay (hc : negligible (fun k ↦ ENNReal.ofReal (expense fit D k))) :
    negligible (fun k ↦ ENNReal.ofReal (∑ u, |early fit D k u|)) := by
  apply Joint.decay
  let P : Polynomial ℕ := (2 * (Polynomial.X + 1)^5)^2 * 8
  refine negligible_of_le ?_ (negligible_polynomial_mul hc P)
  intro k
  have he : P.eval k = (dimension k)^2 * 8 := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  refine (ENNReal.ofReal_le_ofReal (mass (fit k) (cutoff k) (narrow k)
    (High.observer Slot.full D k))).trans ?_
  rw [he, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_ofNat (n := 8) (R := ℝ),
    ← Nat.cast_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.mul_le_mul_right 8 (Nat.pow_le_pow_left (Nat.sub_le _ _) 2))) (by positivity)

noncomputable def allDigits (k : ℕ) :=
  gap (cutoff k) (Slot.full k) (narrow k) (High.observer Slot.full D k) k / 2 / ((k+1:ℕ):ℝ)

theorem all_eq (k : ℕ) :
    |allDigits D k| = scaleGap Slot.full D (fun _ ↦ 0) k := by
  rw [allDigits, telescope_digits, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    abs_div, abs_of_nonneg (Nat.cast_nonneg (k+1) : (0:ℝ) ≤ ((k+1:ℕ):ℝ))]
  unfold scaleGap
  rw [div_eq_iff (by positivity), mul_comm, step, ← Restriction.telescope]
  rfl

noncomputable def remainder (k : ℕ) :=
  allDigits D k - (∑ u, early fit D k u) / 2 / ((k+1:ℕ):ℝ)

theorem circular_iff
    (hj : negligible (fun k ↦ ENNReal.ofReal (Joint.cost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense fit D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder fit D k|) := by
  rw [Joint.circular_iff D hj]
  simp_rw [← all_eq]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (early_decay fit D hc)
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [remainder, sub_sub_cancel, abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (Nat.cast_nonneg (k+1) : (0:ℝ) ≤ ((k+1:ℕ):ℝ))]
  refine (div_le_self (by positivity) (by norm_cast; omega)).trans ?_
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (Finset.abs_sum_le_sum_abs _ _)

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Digit.Suffix
