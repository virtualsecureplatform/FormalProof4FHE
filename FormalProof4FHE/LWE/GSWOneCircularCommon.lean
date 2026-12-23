import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFloodFamily
import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalFamily
import FormalProof4FHE.LWE.GSWOneCircularMaskShear

/-! # Translating all mask rows together in the fresh stored-key game -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Common
open Restriction GSWSelfKey Prediction GSWSampling Tangent.Clique

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p W : ℕ)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "Z" => (fun s : Bits n ↦ Direct.signal g p s ∅)

def mass (s : Bits n) := (Finset.univ.filter fun i ↦ s i = true).card

def high (s : Bits n) : V :=
  fun j ↦ ((Z s j).val / (mass s * W) : ℕ)

def shift (s : Bits n) : Mat := fun _ j ↦ W * high g p W s j

def rest (s : Bits n) : V :=
  fun j ↦ ((Z s j).val % (mass s * W) : ℕ)

theorem split (s : Bits n) :
    vecMul (binaryEmbed s) (shift g p W s) + rest g p W s = Direct.signal g p s ∅ := by
  funext j
  have h : (∑ i, (binaryEmbed s i : ZMod q)) = (mass s : ZMod q) := by
    simp [mass, binaryEmbed]
  simp only [Pi.add_apply, vecMul, dotProduct, shift, ← Finset.sum_mul, h, high, rest]
  rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, add_comm,
    Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem small (hw : 0 < W) (s : Bits n) (j : Fin M) :
    (LatticeCrypto.centeredRepr (rest g p W s j)).natAbs ≤ n * W := by
  apply (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le _).trans
  by_cases h : mass s = 0
  · have hs : s = fun _ ↦ false := by
      funext i
      by_contra hi
      have ht : s i = true := Bool.eq_true_of_not_eq_false hi
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i,ht⟩⟩)) h
    subst s
    simp [zero_signal g p]
  · exact (Nat.mod_lt _ (Nat.mul_pos (Nat.pos_of_ne_zero h) hw)).le.trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _ |>.trans (by simp)))

theorem public_zero (s : Bits n) (j : Fin p) :
    high g p W s (Fin.castAdd (GSWQuadraticPreimageGSW.columns g n) j) = 0 := by
  have h (i : Fin M) : Direct.signal g p s ∅ i =
      (∑ a, binaryEmbed s a * Layout.affine g n p a i) +
        Layout.cross g n p (binaryEmbed s) i - Layout.cross g n p (offset s ∅) i := rfl
  have hh (i : Fin M) (hi : Direct.signal g p s ∅ i = 0) : high g p W s i = 0 := by
    simp [high, hi]
  apply hh
  refine (h _).trans ?_
  unfold Layout.affine Layout.cross
  simp

variable (R rounds : ℕ) (D : Observer g n p)
local notation "χ" => UniformInterval.sample q R rounds
local notation "F" => smooth g p χ D

set_option maxHeartbeats 800000 in
theorem noise (hw : 0 < W) (s : Bits n) (A : Mat) (x : V) :
    |F A (x + rest g p W s) - F A x| ≤ Reduction.loss M R rounds (n * W) := by
  have hi := FiniteProduct.tvDist_add_fin_mOfFn_le_sum M χ (rest g p W s)
  have hd := (tvDist_bind_right_le (fun e ↦ liftObserver g n p D (A, x + e)) _ _).trans hi
  have hb := (abs_probOutput_toReal_sub_le_tvDist _ _).trans hd
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hb
  unfold smooth
  simp only [add_assoc]
  refine hb.trans ?_
  unfold Reduction.loss
  refine le_trans (b := ∑ _ : Fin M, (((n * W : ℕ) : ℝ) / (2 * R + 1) +
    2 * (1 / 2 : ℝ) ^ rounds)) ?_ (by simp [mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hh := small g p W hw s i
  gcongr

noncomputable def changeMean :=
  𝔼 s : Bits n, 𝔼 A : Mat,
    (F (A - shift g p W s) (vecMul (binaryEmbed s) A) - F A (vecMul (binaryEmbed s) A))

theorem comparison (hw : 0 < W) :
    |Direct.curve g p χ D ∅ - changeMean g p W R rounds D| ≤
      Reduction.loss M R rounds (n * W) := by
  rw [signed, changeMean]
  unfold offsetMean
  rw [Finset.expect_comm, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  simp only [contrast, Finset.expect_sub_distrib, sub_sub_sub_cancel_right]
  rw [show (𝔼 A : Mat, F (A - shift g p W s) (vecMul (binaryEmbed s) A)) =
      𝔼 A : Mat, F A (vecMul (binaryEmbed s) (A + shift g p W s)) from by
    refine Fintype.expect_equiv (Equiv.subRight (shift g p W s)) _ _ fun A ↦ ?_
    simp]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_)
  rw [← split g p W s, vecMul_add, ← add_assoc]
  exact noise g p W R rounds D hw s A _

/-- Equal public masks, all row differences, and every mask entry modulo W.
The observer may use every body, including the public ones. -/
def Factors (hw : W ∣ q) : Prop :=
  ∀ (A B : Mat) (x : V),
    (∀ i (j : Fin p), A i (Fin.castAdd (GSWQuadraticPreimageGSW.columns g n) j) =
      B i (Fin.castAdd (GSWQuadraticPreimageGSW.columns g n) j)) →
    (∀ i l j, A i j - A l j = B i j - B l j) →
    (∀ i j, ZMod.castHom hw (ZMod W) (A i j) = ZMod.castHom hw (ZMod W) (B i j)) →
    liftObserver g n p D (A,x) = liftObserver g n p D (B,x)

theorem projected {hw : W ∣ q} (h : Factors g p W D hw) :
    changeMean g p W R rounds D = 0 := by
  have he (s : Bits n) (A : Mat) (x : V) :
      F (A - shift g p W s) x = F A x := by
    have heq (y : V) := h (A - shift g p W s) A y
      (by intro i j; exact sub_eq_self.mpr (mul_eq_zero_of_right _ (public_zero g p W s j)))
      (by intro i l j; simp only [Matrix.sub_apply, shift]; abel)
      (by intro i j; rw [Matrix.sub_apply, map_sub, shift, map_mul, map_natCast, ZMod.natCast_self, zero_mul, sub_zero])
    simp only [smooth, heq]
  simp [changeMean, he]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable (O : ∀ k, ViewObserver k)

noncomputable def movement (k : ℕ) :=
  changeMean (native k) (publicSamples k) (weight k) (wideRadius k) (retries k) (O k)

theorem approximation :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (O k) -
        (|movement O k|)|) := by
  refine negligible_of_le ?_ (Transport.Flood.loss_negligible (fun k ↦ dimension k * weight k)
    Direct.Flip.Original.size (fun k ↦ ?_))
  · intro k
    apply ENNReal.ofReal_le_ofReal
    rw [← Direct.origin]
    exact (abs_abs_sub_abs_le _ _).trans (comparison _ _ _ _ _ _ (by unfold weight; positivity))
  · rw [Direct.Flip.Original.size_eq]
    exact Nat.mul_le_mul (by omega) (by omega)

theorem circular_iff :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |movement O k|) := by
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h (approximation O))
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [neg_le_abs (advantage (native k) (dimension k) (publicSamples k)
      (fresh k) (O k) - |movement O k|)]
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h (approximation O))
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [le_abs_self (advantage (native k) (dimension k) (publicSamples k)
      (fresh k) (O k) - |movement O k|)]

theorem divides (k : ℕ) : weight k ∣ modulus k := by
  unfold weight modulus
  exact pow_dvd_pow _ (Nat.sub_le ..)

theorem projected_security (h : ∀ k, Factors (native k) (publicSamples k)
    (weight k) (O k) (divides k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (O k))) := by
  apply (circular_iff O).mpr
  have hz (k : ℕ) : movement O k = 0 := projected _ _ _ _ _ _ (h k)
  simpa only [hz, abs_zero, ENNReal.ofReal_zero] using
    (show negligible (fun _ : ℕ ↦ (0 : ℝ≥0∞)) from negligible_zero)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Common
