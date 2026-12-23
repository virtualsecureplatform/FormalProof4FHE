import FormalProof4FHE.LWE.GSWOneCircularSketchAdaptive
import FormalProof4FHE.LWE.GSWOneCircularShuffleSize

/-! # Removing all low-order body interactions of an unrestricted observer -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch
open GSWSampling Security Interaction Internal.Shuffle

variable {q n m : ℕ} [NeZero q]

def restrict (S : Groups m) : Vec q m →+ (↥S → ZMod q) where
  toFun b i := b i.val
  map_zero' := rfl
  map_add' _ _ := rfl

def fill (S : Groups m) (base : Vec q m) (y : ↥S → ZMod q) : Vec q m :=
  fun j ↦ if hj : j ∈ S then y ⟨j,hj⟩ else base j

variable (χ : ProbComp (ZMod q)) (F : Bits n → Vec q m)
  (D : BatchTranscript (ZMod q) n m → ProbComp Bool)
  (base : Mask q n m → Vec q m)

def partialTest (S : Groups m) (x : BatchTranscript (ZMod q) n m) :=
  D (x.1, fill S (base x.1) (restrict S x.2))

noncomputable def gap (S : Groups m) :=
  score (raw χ F) (partialTest D base S) - score (raw χ 0) (partialTest D base S)

theorem gap_bound (S : Groups m) :
    |gap χ F D base S| ≤ Real.sqrt ((q:ℝ)^S.card / (2:ℝ)^n) := by
  have he := raw_bound χ F (restrict S) (fun A y ↦ D (A, fill S (base A) y))
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card, Nat.cast_pow] at he
  exact he

theorem low_function (f : Groups m → ℝ) (h : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hpart : ∀ S : Groups m, S.card ≤ h → |f S| ≤ B) :
    ∑ S ∈ small m h, |coeff f S| ≤ (((m:ℝ)+1)*2)^h * B := by
  have term (S : Groups m) (hs : S ∈ small m h) :
      |coeff f S| ≤ (2:ℝ)^h * B := by
    have hh : S.card ≤ h := (Finset.mem_filter.mp hs).2
    rw [inversion]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (s := S.powerset) (g := fun _ ↦ B) (fun W _ ↦ ?_)).trans ?_
    · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hpart _ ((Finset.card_le_card Finset.sdiff_subset).trans hh)
    · rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hh) hb
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast small_card m h)
    (mul_nonneg (by positivity) hb)

theorem low_of_bound (h : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hpart : ∀ S : Groups m, S.card ≤ h → |gap χ F D base S| ≤ B) :
    ∑ S ∈ small m h, |coeff (gap χ F D base) S| ≤ (((m:ℝ)+1)*2)^h * B :=
  low_function _ h hb hpart

theorem low_bound (h : ℕ) :
    ∑ S ∈ small m h, |coeff (gap χ F D base) S| ≤
      (((m:ℝ)+1)*2)^h * Real.sqrt ((q:ℝ)^h / (2:ℝ)^n) := by
  apply low_of_bound χ F D base h (Real.sqrt_nonneg _)
  intro S hs
  exact (gap_bound χ F D base S).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast NeZero.pos q) hs) (by positivity)))

noncomputable def high (h : ℕ) :=
  ∑ S ∈ Finset.univ \ small m h, coeff (gap χ F D base) S

theorem split_of_bound (h : ℕ) {B : ℝ}
    (hb : ∑ S ∈ small m h, |coeff (gap χ F D base) S| ≤ B) :
    |(score (raw χ F) D - score (raw χ 0) D) - high χ F D base h| ≤ B := by
  have hall : partialTest D base Finset.univ = D := by
    funext x
    have he : fill Finset.univ (base x.1) (restrict Finset.univ x.2) = x.2 := by
      funext j
      simp [fill, restrict]
    simp only [partialTest, he]
  have hsum := Interaction.expand (gap χ F D base) Finset.univ
  simp only [monomialAt, Finset.subset_univ, ite_true, mul_one] at hsum
  rw [show gap χ F D base Finset.univ = _ from by unfold gap; rw [hall]] at hsum
  rw [hsum, high, ← Finset.sum_sdiff (Finset.subset_univ (small m h)), add_sub_cancel_left]
  exact (Finset.abs_sum_le_sum_abs _ _).trans hb

theorem split_bound (h : ℕ) :
    |(score (raw χ F) D - score (raw χ 0) D) - high χ F D base h| ≤
      (((m:ℝ)+1)*2)^h * Real.sqrt ((q:ℝ)^h / (2:ℝ)^n) :=
  split_of_bound χ F D base h (low_bound χ F D base h)

end FormalProof4FHE.LWE.GSWOneCircular.Sketch
