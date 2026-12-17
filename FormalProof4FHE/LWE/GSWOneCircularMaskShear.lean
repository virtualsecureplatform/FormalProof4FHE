import FormalProof4FHE.LWE.GSWOneCircularMaskSubspaceFamily
import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalBound

/-! # A binary LWE test for the linear component of the full fresh-key signal -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
open Restriction GSWSelfKey Prediction GSWSampling Tangent.Clique Extrapolate

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "S" => LearningWithErrors.distr (binary n M χ)
local notation "U" => LearningWithErrors.uniformDistr (binary n M χ)
local notation "Z" => (fun s : Bits n ↦ Direct.signal g p s ∅)

variable (L : Masks q n (errorCount g n p))

def translate (X : Raw) := liftObserver g n p D (X - (L,0))

def test := Extrapolate.signed 0 (translate g p D L) (liftObserver g n p D)

noncomputable def gap := delta S U (test g p D L)

theorem uniform_score :
    score U (translate g p D L) = score U (liftObserver g n p D) := by
  rw [show U = ($ᵗ Raw) from AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  let e := Equiv.subRight ((L,0) : Raw)
  unfold score
  exact congrArg ENNReal.toReal (probOutput_congr (rfl : true = true)
    (evalDist_bind_bijective_uniform_cross e e.bijective (liftObserver g n p D)))

theorem real_score :
    score S (translate g p D L) =
      𝔼 A : Mat, 𝔼 s : Bits n, smooth g p χ D (A-L) (vecMul (binaryEmbed s) A) := by
  rw [Direct.Flip.Original.real_score]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [score, Tangent.Twin.fixed, bind_assoc, pure_bind, translate, smooth,
    Prod.mk_sub_mk, sub_zero]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]

theorem score_zero :
    score S (liftObserver g n p D) =
      𝔼 A : Mat, 𝔼 s : Bits n, smooth g p χ D A (vecMul (binaryEmbed s) A) := by
  have h : translate g p D (0 : Mat) = liftObserver g n p D := by
    funext X
    change liftObserver g n p D (X - 0) = _
    rw [sub_zero]
  simpa [h] using real_score g p χ D (0 : Mat)

def missing (s : Bits n) := Direct.signal g p s ∅ - vecMul (binaryEmbed s) L

theorem zero : missing g p L (fun _ ↦ false) = 0 := by
  have hb : (binaryEmbed (fun _ : Fin n ↦ false) : Fin n → ZMod q) = 0 := by
    ext; simp [binaryEmbed]
  unfold missing
  have hs : Direct.signal g p (fun _ : Fin n ↦ false) ∅ = 0 := zero_signal g p
  rw [hs, hb, zero_vecMul, sub_zero]

theorem quadratic (s : Bits n) :
    missing g p (Layout.affine g n p) s = Layout.cross g n p (binaryEmbed s) := by
  have hz : (offset s ∅ : Fin n → ZMod q) = 0 := by ext; simp [offset]
  have hc : Layout.cross g n p 0 = 0 := by
    funext j
    unfold Layout.cross
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp <;> rfl
  simp [missing, Direct.signal, hz, hc]

theorem identity :
    (𝔼 A : Mat, functional (missing g p L) A (centered g p χ D (A-L))) =
      2 * (Direct.curve g p χ D ∅ - 2 * gap g p χ D L) := by
  have hm : (𝔼 A : Mat, 𝔼 s : Bits n, smooth g p χ D (A-L)
      (vecMul (binaryEmbed s) A + missing g p L s)) =
      𝔼 A : Mat, 𝔼 s : Bits n, smooth g p χ D A (vecMul (binaryEmbed s) A + Z s) := by
    refine Fintype.expect_equiv (Equiv.subRight L) _ _ fun A ↦ ?_
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    rw [show (Equiv.subRight L) A = A-L from rfl, vecMul_sub, missing]
    congr 1
    abel
  have he (A : Mat) (s : Bits n) :
      contrast (missing g p L) (centered g p χ D (A-L)) s A =
      2 * (smooth g p χ D (A-L) (vecMul (binaryEmbed s) A + missing g p L s) -
        smooth g p χ D (A-L) (vecMul (binaryEmbed s) A)) := by
    simp only [contrast, centered, PiLp.toLp_apply]
    ring
  rw [gap, test, delta_signed, delta, delta, uniform_score, real_score, score_zero, Mask.signed]
  change (𝔼 A : Mat, offsetMean (missing g p L) (centered g p χ D (A-L)) A) = _
  simp only [offsetMean, he]
  simp only [← Finset.mul_expect, Finset.expect_sub_distrib, hm, contrast]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Shear
