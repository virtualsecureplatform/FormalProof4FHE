import FormalProof4FHE.LWE.GSWOneCircularHelperEntropySplit

/-! # A common ordinary batch for related candidates -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "U" => ZMod (padding k)
local notation "m" => count (atRoot k) + count (atRoot k)
abbrev Environment (j : ℕ) := Projection j × (Image j → Observation j)

def environment (hk : atRoot k ≤ k) : ProbComp (Environment k) := do
  let c ← $ᵗ Matrix (Fin N) (Fin M) U
  let h ← $ᵗ Recycle.Coins (m) M
  let H ← $ᵗ Base k
  let C ← $ᵗ Projection k
  let E ← matrixErrorSampler N (m) (narrow (atRoot k))
  let e ← ProbComp.sampleIID M (fresh k)
  return (C,fun z ↦ (expand (modulus k) c h (C * H + E),
    compressed (modulus_split k hk) h H z + e))

def baseBatch (a : Environment k) (s : Bits N) :=
  a.2 (binaryEmbed s ᵥ* a.1)

noncomputable def fraction (F : Test k) (a : Environment k) :=
  𝔼 s, flag (F s (baseBatch k a s) = true)

theorem environment_model (hk : atRoot k ≤ k) (F : Test k) :
    model k hk F = expectation (environment k hk) (fraction k F) := by
  simp only [model,benchmark,ideal,PartialSearch.event,Amplify.pure_flag,environment,
    Span.bind_E,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  iterate 4
    apply Finset.expect_congr rfl
    intro _ _
  apply congrArg (expectation _)
  funext E
  simp only [fraction,baseBatch,HelperEntropy.exchange]

theorem mean_square {α : Type} [Fintype α] (P : ProbComp α) (f : α → ℝ) :
    (expectation P f)^2 ≤ expectation P (fun x ↦ (f x)^2) := by
  let z := expectation P f
  have hh := Span.mono_E P fun a ↦ sq_nonneg (z - f a)
  simp only [sub_sq,expectation_add,SquaredBias.expectation_sub,expectation_const,
    expectation_const_mul] at hh
  unfold z at hh
  linarith only [hh]

theorem mean_fourth {α : Type} [Fintype α] (P : ProbComp α) (f : α → ℝ) :
    (expectation P f)^4 ≤ expectation P (fun a ↦ (f a)^4) := by
  simp only [show 4 = 2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (mean_square P f) 2).trans (mean_square P (fun a ↦ (f a)^2))

variable (π : Split k) (F : Test k) (a : Environment k)

def succeeds (x y : Half k) :=
  F (assemble k π (x,y)) (baseBatch k a (assemble k π (x,y))) = true

theorem fraction_eq :
    fraction k F a = 𝔼 x, 𝔼 y, flag (succeeds k π F a x y) := by
  have ht := Fintype.expect_equiv (assemble k π)
    (fun t ↦ flag (succeeds k π F a t.1 t.2))
    (fun s ↦ flag (F s (baseBatch k a s) = true)) (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product] at ht
  exact ht.symm

theorem common {x x' y y' : Half k}
    (hx : firstImage k π a.1 x = firstImage k π a.1 x')
    (hy : secondImage k π a.1 y = secondImage k π a.1 y') :
    baseBatch k a (assemble k π (x,y)) = baseBatch k a (assemble k π (x',y')) :=
  congrArg a.2 (shared k π _ hx hy)

end

/-! ## Simultaneous recovery on four related stored views -/

section
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "R" => ZMod (modulus k)

variable (π : Split k) (F : Test k)
variable (L R' : Environment k → Half k → Half k → Prop)
noncomputable def fourAt (a : Environment k) :=
  grid (firstImage k π a.1) (secondImage k π a.1)
    (full (succeeds k π F a) (L a) (R' a))

/-- The four shifts of the GSW signal are evaluated on a *single*
ordinary batch, including the public rows and the same noise. -/
theorem one_batch (a : Environment k) :
    fourAt k π F L R' a =
      grid (firstImage k π a.1) (secondImage k π a.1) (fun x x' y y' ↦
        let B := baseBatch k a (assemble k π (x,y))
        full (fun u v ↦ F (assemble k π (u,v)) B = true) (L a) (R' a) x x' y y') := by
  have eq (x x' y y')
      (hx : firstImage k π a.1 x = firstImage k π a.1 x')
      (hy : secondImage k π a.1 y = secondImage k π a.1 y') :
      full (succeeds k π F a) (L a) (R' a) x x' y y' =
      full (fun u v ↦ F (assemble k π (u,v)) (baseBatch k a (assemble k π (x,y))) = true)
        (L a) (R' a) x x' y y' := by
    unfold full succeeds
    rw [← common k π a hx (rfl : secondImage k π a.1 y = _),
      ← common k π a (rfl : firstImage k π a.1 x = _) hy,← common k π a hx hy]
  exact le_antisymm (grid_mono _ _ fun _ _ _ _ hx hy ↦ (eq _ _ _ _ hx hy).le)
    (grid_mono _ _ fun _ _ _ _ hx hy ↦ (eq _ _ _ _ hx hy).ge)

theorem four_upper (a : Environment k) :
    fourAt k π F L R' a ≤ fraction k F a := by
  rw [fraction_eq k π]
  exact grid_upper _ _ _ _ _

theorem four_lower (a : Environment k)
    (hl : SmallSet k (L a)) (hr : SmallSet k (R' a)) :
    (fraction k F a)^4 ≤ fourAt k π F L R' a + (repeatLoss k + repeatLoss k) := by
  rw [fraction_eq k π]
  exact grid_lower (firstImage k π a.1) (secondImage k π a.1)
    (succeeds k π F a) (L a) (R' a) (allowance k) (allowance k) hl hr

noncomputable def fourScore (f : Guess k) :=
  if hk : atRoot k ≤ k then
    expectation (environment k hk) (fourAt k π (recover k f) L R')
  else 0

theorem four_le (f : Guess k) :
    fourScore k π L R' f ≤ compressedRecovery k f := by
  unfold fourScore compressedRecovery
  split
  · rw [environment_model]
    exact Span.mono_E _ (four_upper k π _ L R')
  exact le_rfl

theorem le_four (f : Guess k) (hk : atRoot k ≤ k)
    (hl : ∀ a, SmallSet k (L a)) (hr : ∀ a, SmallSet k (R' a)) :
    (compressedRecovery k f)^4 ≤ fourScore k π L R' f + (repeatLoss k + repeatLoss k) := by
  rw [compressedRecovery,dite_eq_left hk,environment_model,fourScore,dite_eq_left hk]
  refine (mean_fourth _ _).trans ?_
  have hh := Span.mono_E (environment k hk)
    (fun a ↦ four_lower k π (recover k f) L R' a (hl a) (hr a))
  rw [expectation_add,expectation_const] at hh
  exact hh

theorem compressed_nonneg (f : Guess k) : 0 ≤ compressedRecovery k f := by
  rw [← offset_zero]
  exact offset_nonneg _ _ _

abbrev Rejections (j : ℕ) := Environment j → Half j → Half j → Prop

/-- Each split and both excluded sets can be chosen separately at every
parameter. No efficiency assumption is made on the exclusions. -/
theorem circular_iff_four (hl : Hard dimension)
    (S : ∀ j, Split j) (S₀ T : ∀ j, Rejections j)
    (hu : ∀ j a, SmallSet j (S₀ j a)) (ht : ∀ j a, SmallSet j (T j a)) :
    Circular ↔ ∀ (B : Polynomial ℕ) (f : ∀ j, Guess j),
      (∀ j i, Builds (StoredParity.Circuit.wires j) {fun x ↦ f j x i} (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (fourScore j (S j) (S₀ j) (T j) (f j))) := by
  rw [circular_iff_compressed hl]
  constructor
  · intro h B f hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (four_le _ _ _ _ _)) (h B f hf)
  intro h B f hf
  apply SearchFiber.decay_of_square _ (fun j ↦ compressed_nonneg j (f j))
  apply SearchFiber.decay_of_square _ (fun _ ↦ sq_nonneg _)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h B f hf)
    (negligible_ofReal_add repeat_small repeat_small))
  filter_upwards [smaller] with j hj
  rw [← pow_mul]
  exact ENNReal.ofReal_le_ofReal (le_four _ _ _ _ _ hj (hu j) (ht j))

/-- Both blocks must change, and all four outputs must be correct. -/
theorem circular_iff_distinct (hl : Hard dimension) (S : ∀ j, Split j) :
    Circular ↔ ∀ (B : Polynomial ℕ) (f : ∀ j, Guess j),
      (∀ j i, Builds (StoredParity.Circuit.wires j) {fun x ↦ f j x i} (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal
        (fourScore j (S j) (fun _ ↦ Eq) (fun _ ↦ Eq) (f j))) :=
  circular_iff_four hl S (fun _ _ ↦ Eq) (fun _ _ ↦ Eq)
    (fun j _ ↦ equality_small j) (fun j _ ↦ equality_small j)

end

/-! ## Changing from conditional resampling to a uniform pair -/

section

variable {α γ : Type} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]
variable (g : α → γ)
noncomputable def multiplier (x : α) : ℝ :=
  ((Fintype.card γ : ℝ) * (fiber g (g x)).card) / Fintype.card α

noncomputable def weighted (F : α → α → ℝ) :=
  (Fintype.card γ : ℝ) * (𝔼 x, 𝔼 y, flag (g y = g x) * F x y)

theorem multiplier_pos (x : α) : 0 < multiplier g x := by
  have := (has_point g x).card_pos
  unfold multiplier
  positivity

theorem weighted_eq (F : α → α → ℝ) :
    weighted g F = resample g (fun x y ↦ multiplier g x * F x y) := by
  unfold weighted resample
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  rw [← Finset.mul_expect,Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card]
  simp only [flag,ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.card_univ]
  have hf : (fiber g (g x)).card ≠ 0 := (has_point g x).card_pos.ne'
  unfold multiplier
  change (Fintype.card γ:ℝ) * ((∑ y ∈ fiber g (g x), F x y) / Fintype.card α) = _
  field_simp

theorem inverse_mean :
    resample g (fun x _ ↦ (multiplier g x)⁻¹) ≤ 1 := by
  rw [resample_first,Fintype.expect_eq_sum_div_card,← Finset.sum_fiberwise Finset.univ g,
    div_le_iff₀ (by positivity),one_mul]
  have ha (t : γ) :
      (∑ x ∈ fiber g t, (multiplier g x)⁻¹) ≤ (Fintype.card α:ℝ) / Fintype.card γ := by
    by_cases h : (fiber g t).Nonempty
    · have he (x) (hx : x ∈ fiber g t) :
          (multiplier g x)⁻¹ = (((Fintype.card γ:ℝ)*(fiber g t).card) / Fintype.card α)⁻¹ := by
        rw [multiplier,(Finset.mem_filter.mp hx).2]
      have hp := h.card_pos
      rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    positivity
  refine (Finset.sum_le_sum (fun t _ ↦ ha t)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

omit [Nonempty γ] [Fintype γ] [Nonempty α] in
theorem resample_scale (a : ℝ) (F : α → α → ℝ) :
    resample g (fun x y ↦ a * F x y) = a * resample g F := by
  simp only [resample,← Finset.mul_expect]

theorem resample_weighted (F : α → α → ℝ) (hf : ∀ x y, F x y ∈ Set.Icc (0:ℝ) 1)
    (a : ℝ) : 2*a*resample g F ≤ weighted g F + a^2 := by
  have he (x y : α) :
      2*a*F x y ≤ multiplier g x * F x y + a^2 * (multiplier g x)⁻¹ := by
    let w := multiplier g x
    have hw : 0 < w := multiplier_pos g x
    have hm : 2*a ≤ w + a^2*w⁻¹ := by
      apply (mul_le_mul_iff_left₀ hw).mp
      rw [add_mul,mul_assoc (a^2),inv_mul_cancel₀ hw.ne']
      linarith only [sq_nonneg (a-w)]
    exact (mul_le_mul_of_nonneg_right hm (hf x y).1).trans (by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (hf x y).2))
  rw [weighted_eq,← resample_scale]
  refine (resample_le (g := g) (fun x y _ ↦ he x y)).trans ?_
  rw [resample_add,resample_scale]
  exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (inverse_mean g))

theorem weighted_square (F : α → α → ℝ) (hf : ∀ x y, F x y ∈ Set.Icc (0:ℝ) 1) :
    (resample g F)^2 ≤ weighted g F := by
  linarith only [resample_weighted g F hf (resample g F)]

theorem weighted_complement (F : α → α → ℝ) (hf : ∀ x y, F x y ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ weighted g (fun x y ↦ 1 - F x y) + 2 * resample g F := by
  have ht := resample_weighted g (fun x y ↦ 1 - F x y) (by
    intro x y
    exact ⟨sub_nonneg.mpr (hf x y).2,sub_le_self _ (hf x y).1⟩) 1
  have he : resample g (fun x y ↦ 1 - F x y) = 1 - resample g F := by
    simp only [resample,Finset.expect_sub_distrib,Finset.expect_const (has_point g _),
      Finset.expect_const Finset.univ_nonempty]
  rw [he] at ht
  linarith only [ht]

end

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
