import FormalProof4FHE.LWE.GSWOneCircularMaskMenu

/-! # Secret-dependent choice with one narrow binary LWE test -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique

variable {q d n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Block.Pool.LayoutAt d n) (t : Bits (n-d) → Fin n → ZMod q)

def tangent : Model g p d n where
  layout := e
  slope b := Layout.affine g n p + derivative g p (t b)
  offset b := -Layout.cross g n p (t b)

theorem tangent_phase (s : Bits n) :
    phase g p (tangent g p e t) s = Direct.signal g p s ∅ -
      Layout.cross g n p (binaryEmbed s - t ((join e Bool).symm s).2) := by
  let y := t ((join e Bool).symm s).2
  have he := polar g p (binaryEmbed s - y) y
  rw [sub_add_cancel] at he
  have h := Shear.quadratic g p s
  unfold Shear.missing at h
  rw [sub_eq_iff_eq_add'.mp h, he]
  change vecMul (binaryEmbed s) (Layout.affine g n p + derivative g p y) +
    -Layout.cross g n p y = _
  rw [vecMul_add]
  abel

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r N : ℕ → ℕ} [∀ k, NeZero (N k)]
  (D : ∀ k, ViewObserver k)
  (C : ∀ k, Fin (N k) → Model (native k) (publicSamples k) (r k) (dimension k))
  (i : ∀ k, Bits (dimension k) → Fin (N k))

def trial (k : ℕ) := pooled (native k) (publicSamples k) (D k) (C k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (r k) (count k + count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (trial D C k))

noncomputable def remainder (k : ℕ) :=
  discrepancy (native k) (publicSamples k) (fresh k) (D k) (C k) (i k)

theorem double_wide (T : ∀ k, BatchTranscript (ZMod (modulus k)) (r k)
    (count k + count k) → ProbComp Bool)
    (hc : negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (r k) (count k + count k) (narrow k))
      (NoiseFlooding.reduction (fresh k) (T k))))) :
    negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (r k) (count k + count k) (fresh k)) (T k))) := by
  refine negligible_of_le ?_ (negligible_ofReal_add hc
    (negligible_ofReal_add native_overhead_negligible native_overhead_negligible))
  intro k
  apply ENNReal.ofReal_le_ofReal
  refine (zero_narrow (r k) (narrow k) (wideRadius k) (retries k)
    (narrow_support_bound k) (T k)).trans (add_le_add le_rfl ?_)
  unfold overhead Reduction.loss
  rw [Nat.cast_add, add_mul]
  apply add_le_add <;> gcongr <;> exact Nat.le_add_right _ _

theorem wide (hc : negligible (fun k ↦ ENNReal.ofReal (cost D C k))) :
    negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (r k) (count k + count k) (fresh k)) (trial D C k))) :=
  double_wide (r := r) (trial D C) hc

theorem error_negligible (P : Polynomial ℕ) (hp : ∀ k, 16 * N k ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D C k))) :
    negligible (fun k ↦ ENNReal.ofReal |Direct.curve (native k) (publicSamples k)
      (fresh k) (D k) ∅ - remainder D C i k|) := by
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ (negligible_polynomial_mul (wide D C hc) P)
  intro k
  rw [sq_abs]
  refine (ENNReal.ofReal_le_ofReal (selection (native k) (publicSamples k)
    (fresh k) (D k) (C k) (i k))).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast hp k

theorem circular_iff (P : Polynomial ℕ) (hp : ∀ k, 16 * N k ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D C k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D C i k|) := by
  simp_rw [← Direct.origin]
  exact Internal.Shuffle.transfer _ _ (error_negligible D C i P hp hc)

theorem of_bracket (P : Polynomial ℕ) (hp : ∀ k, 16 * N k ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D C k)))
    (j : ∀ k, Bits (dimension k) → Fin (N k))
    (hi : negligible (fun k ↦ ENNReal.ofReal (remainder D C i k)))
    (hj : negligible (fun k ↦ ENNReal.ofReal (-remainder D C j k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  simp_rw [← Direct.origin]
  have hu := negligible_ofReal_add hi (error_negligible D C i P hp hc)
  have hl := negligible_ofReal_add hj (error_negligible D C j P hp hc)
  refine negligible_of_le ?_ (negligible_add hu hl)
  intro k
  let x := Direct.curve (native k) (publicSamples k) (fresh k) (D k) ∅
  rcases le_total 0 x with h | h
  · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg h]
    linarith [le_abs_self (x - remainder D C i k)]
  · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (x - remainder D C j k)]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu
