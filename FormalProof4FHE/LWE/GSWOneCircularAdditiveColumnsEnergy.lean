import FormalProof4FHE.LWE.GSWOneCircularAdditiveColumnsImage

/-! # Second moment across all binary secrets for dense additive measurements -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.AdditiveColumns
open GSWSampling GSWSelfKey Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Sketch (Vec Bits Mask)

/-! ## Accounting separately for the energy of a replay test -/

section

variable {A G : Type} [Fintype A] [Fintype G] [Nonempty G]
local notation "C" => (Fintype.card G : ℝ)

theorem expect_scaled (f : G → ℝ) : (𝔼 x, C * f x) = ∑ x, f x := by
  rw [← Finset.mul_expect,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]

theorem product (D F : A → G → ℝ) :
    (𝔼 a, ∑ x, D a x * F a x)^2 ≤
      (C * 𝔼 a, ∑ x, D a x ^ 2) * 𝔼 a, 𝔼 x, F a x ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq
    ((Finset.univ : Finset A) ×ˢ (Finset.univ : Finset G))
    (fun z ↦ C * D z.1 z.2) (fun z ↦ F z.1 z.2)
  have hh (a : A) : (𝔼 x, (C * D a x)^2) = C * ∑ x, D a x ^ 2 := by
    simp only [mul_pow,sq (Fintype.card G : ℝ),mul_assoc,← Finset.mul_expect]
    rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  simp only [Finset.expect_product,hh,mul_assoc,expect_scaled] at h
  rw [← Finset.mul_expect] at h
  exact h

end

section

variable {J G : Type} [Fintype J] [Fintype G] [AddCommGroup J] [AddCommGroup G]

theorem uniform_image (L : J →+ G) (hl : Function.Surjective L) (f : G → ℝ) :
    (𝔼 g, f g) = 𝔼 j, f (L j) := by
  have he (j : J) : (𝔼 g, f (L j+g)) = 𝔼 g, f g :=
    Fintype.expect_equiv (Equiv.addLeft (L j)) _ _ fun _ ↦ rfl
  have hf (g : G) : (𝔼 j, f (L j+g)) = 𝔼 j, f (L j) := by
    obtain ⟨t,rfl⟩ := hl g
    exact Fintype.expect_equiv (Equiv.addRight t) _ _ fun j ↦ by simp
  calc
    _ = 𝔼 j, 𝔼 g, f (L j+g) := by simp only [he,Finset.expect_const Finset.univ_nonempty]
    _ = _ := by rw [Finset.expect_comm]; simp only [hf,Finset.expect_const Finset.univ_nonempty]

end

/-! ## Testing all secrets with one function -/

section

variable {A G J : Type} [Fintype A] [Fintype G] [Fintype J]
variable (v : J → A → G → ℝ) (c : J → ℝ)

theorem expand (h : ∀ i j, i ≠ j → ∀ x, (𝔼 a, v i a x * v j a x) = 0) :
    (𝔼 a, ∑ x, (∑ i, c i * v i a x)^2) =
    ∑ i, c i ^ 2 * 𝔼 a, ∑ x, v i a x ^ 2 := by
  classical
  have he (i : J) (x : G) :
      (𝔼 a, ∑ j, (c i * v i a x) * (c j * v j a x)) =
      c i ^ 2 * 𝔼 a, v i a x ^ 2 := by
    rw [Finset.expect_sum_comm,Finset.sum_eq_single i]
    · simp only [← sq,mul_pow,← Finset.mul_expect]
    · intro j _ hj
      simp only [mul_mul_mul_comm (c i) _ (c j),← Finset.mul_expect,h i j (Ne.symm hj),mul_zero]
    · simp
  conv_lhs =>
    simp only [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.expect_sum_comm]
  have ht (x : G) :
      (𝔼 a, ∑ i, ∑ j, c i * v i a x * (c j * v j a x)) =
      ∑ i, c i ^ 2 * 𝔼 a, v i a x ^ 2 := by
    rw [Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ he i x
  simp_rw [ht]
  simp only [Finset.expect_sum_comm,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem combine (f : A → G → ℝ) :
    (𝔼 a, ∑ x, (∑ i, c i * v i a x) * f a x) =
    ∑ i, c i * 𝔼 a, ∑ x, v i a x * f a x := by
  simp only [Finset.sum_mul,mul_assoc,Finset.mul_expect,Finset.mul_sum]
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_congr rfl fun a _ ↦ Finset.sum_comm

theorem bessel [Nonempty A] [Nonempty G] (f : A → G → ℝ)
    (hc : ∀ i, c i = 𝔼 a, ∑ x, v i a x * f a x)
    (h : ∀ i j, i ≠ j → ∀ x, (𝔼 a, v i a x * v j a x) = 0)
    {B : ℝ} (hb : ∀ i a, (∑ x, v i a x ^ 2) ≤ B) (hB : 0 ≤ B) :
    (∑ i, c i ^ 2) ≤ (Fintype.card G : ℝ) * B * 𝔼 a, 𝔼 x, f a x ^ 2 := by
  let r := ∑ i, c i ^ 2
  let t := 𝔼 a, 𝔼 x, f a x ^ 2
  have ht : 0 ≤ t := Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hr : 0 < r
  · have hs := product (fun a x ↦ ∑ i, c i * v i a x) f
    rw [combine,expand v c h] at hs
    simp_rw [← hc,← sq] at hs
    have hb' : (∑ i, c i^2 * 𝔼 a, ∑ x, v i a x^2) ≤ r * B := by
      rw [show r = ∑ i, c i ^ 2 from rfl,Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.expect_le Finset.univ_nonempty fun a _ ↦ hb i a) (sq_nonneg _)
    apply le_of_mul_le_mul_left _ hr
    calc
      r * r ≤ (Fintype.card G : ℝ) * (r * B) * t := by
        rw [← sq]
        exact hs.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)) ht)
      _ = _ := by unfold t; ring
  exact (not_lt.mp hr).trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) ht)

end

/-! ## The response difference at each individual secret -/

section

open Sketch.Noisy (mass density)
variable {q n m : ℕ} [NeZero q] {G : Type} [Fintype G] [AddCommGroup G]
variable (χ : ProbComp (ZMod q))

local notation "Mat" => Sketch.Mask q n m
local notation "Bod" => Vec q m
local notation "Test" => Sketch.Mask q n m → Vec q m → ℝ
local notation "T" => Bits n
local notation "X" s:arg A:arg => vecMul (binaryEmbed s : Fin n → ZMod q) A

noncomputable def atShift (f : Test) (s : T) (w : Bod) :=
  𝔼 A : Mat, ∑ e : Bod, mass χ e * f A (X s A + w + e)

noncomputable def change (f : Test) (F : T → Bod) (s : T) :=
  atShift χ f s (F s) - atShift χ f s 0

noncomputable def energy (f : Test) := 𝔼 A, 𝔼 y, f A y ^ 2

theorem energy_nonneg (f : Test) : 0 ≤ energy f :=
  Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

theorem fixed (L : Bod →+ G) (f : G → ℝ) (y : Bod) :
    (∑ e, mass χ e * f (L (y+e))) =
    ∑ g, density L (projected L (mass χ)) g y * f g := by
  have he := projection L (mass χ) (fun g ↦ f (L y + g))
  simp only [map_add]
  refine he.trans ?_
  refine Fintype.sum_equiv (Equiv.addLeft (L y)) _ _ fun g ↦ ?_
  simp [density]

theorem contrast (L : Bod →+ G) (f : Mat → G → ℝ) (F : T → Bod) (s : T) :
    change χ (fun A y ↦ f A (L y)) F s =
      𝔼 A, ∑ g, GSWOneCircular.Mask.contrast F
        (density L (projected L (mass χ)) g) s A * f A g := by
  simp only [change,atShift,add_zero,fixed,GSWOneCircular.Mask.contrast,sub_mul,
    Finset.sum_sub_distrib,Finset.expect_sub_distrib]

theorem energy_factor (L : Bod →+ G) (hl : Function.Surjective L) (f : Mat → G → ℝ) :
    energy (fun A y ↦ f A (L y)) = 𝔼 A, 𝔼 g, f A g ^ 2 := by
  exact Finset.expect_congr rfl fun A _ ↦ (uniform_image L hl (fun g ↦ f A g ^ 2)).symm

theorem compressed (L : Bod →+ G) (hl : Function.Surjective L) (hh : Pr[⊥ | χ] = 0)
    {B : ℝ} (hp : ∀ g, projected L (mass χ) g ∈ Set.Icc (0:ℝ) B)
    (f : Mat → G → ℝ) (F : T → Bod) :
    (∑ s, change χ (fun A y ↦ f A (L y)) F s ^ 2) ≤
      (Fintype.card G:ℝ) * (2*B) * energy (fun A y ↦ f A (L y)) := by
  let p := projected L (mass χ)
  let v := fun s (A : Mat) g ↦ GSWOneCircular.Mask.contrast F (density L p g) s A
  have ht : ∑ g, p g = 1 := projected_total L (mass χ) (Sketch.Noisy.normalized χ hh)
  have hb : 0 ≤ B := (hp 0).1.trans (hp 0).2
  rw [energy_factor L hl]
  exact bessel v _ f (contrast χ L f F)
    (fun i j h g ↦ GSWOneCircular.Mask.orthogonal F (density L p g) i j h)
    (Sketch.Noisy.diagonal L p F hp ht.le) (by positivity)

theorem finite {d : ℕ} (hq : ∃ w : ℕ, q = 2^w) (L : Bod →+ Vec q d)
    (hh : Pr[⊥ | χ] = 0) {H : ℝ} (hH : 1 ≤ H)
    (hm : ∀ z, Pr[= z | χ].toReal ≤ H / q) (f : Mat → Vec q d → ℝ) (F : T → Bod) :
    (∑ s, change χ (fun A y ↦ f A (L y)) F s ^ 2) ≤
      2 * H^d * energy (fun A y ↦ f A (L y)) := by
  have h := compressed χ L.rangeRestrict L.rangeRestrict_surjective hh
    (image χ hq L hh hH hm) (fun A g ↦ f A g.val) F
  have hpos : (0:ℝ) < Fintype.card L.range := by positivity
  rw [mul_left_comm _ 2,mul_div_cancel₀ _ hpos.ne'] at h
  exact h

end

end FormalProof4FHE.LWE.GSWOneCircular.AdditiveColumns
