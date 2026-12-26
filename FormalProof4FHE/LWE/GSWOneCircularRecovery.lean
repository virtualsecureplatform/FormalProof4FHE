import FormalProof4FHE.LWE.GSWOneCircularList

/-! # From the added-bit bias to a search bound on one triangular table -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Query
open Prediction GSWSelfKey High BoundedMoment
open _root_.FormalProof4FHE.LWE.GSWOneCircular.Span

variable {q d : ℕ} [NeZero q]

def fieldBit : Bool ≃ F₂ where
  toFun := code
  invFun z := decide (z = 1)
  left_inv := by decide
  right_inv := by decide

def vectors (d : ℕ) : Bits d ≃ (Fin d → F₂) :=
  Equiv.arrowCongr (Equiv.refl _) fieldBit

def form (s : Bits d) : (Fin d → F₂) →+ F₂ where
  toFun x := dotProduct (binaryEmbed s) x
  map_zero' := by simp
  map_add' _ _ := dotProduct_add _ _ _

def basis (i : Fin d) : Fin d → F₂ := Pi.single i 1

theorem form_basis (s : Bits d) (i : Fin d) : form s (basis i) = code (s i) := by
  change dotProduct (binaryEmbed s) (Pi.single i (1 : F₂)) = _
  rw [dotProduct_single_one]
  rfl

theorem form_label (s u : Bits d) : form s (vectors d u) = code (label s u) := by
  change dotProduct (binaryEmbed s) (binaryEmbed u) = (code (label s u) : ZMod 2)
  rw [inner, ← ZMod.natCast_zmod_val ((overlap s u : ℕ) : ZMod 2), ZMod.val_natCast]
  rcases Nat.mod_two_eq_zero_or_one (overlap s u) with h|h <;> simp [h, Span.code, label]

variable (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (h L : ℕ) [NeZero L]
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def predictor (X : Raw) (x : Fin d → F₂) :=
  oracle a K h L X ((vectors d).symm x)

theorem agreement_law (X : Bits d × Raw) :
    evalDist (($ᵗ (Fin d → F₂)) >>= agreement (predictor a K h L X.2) (form X.1)) =
      evalDist (randomCheck a K h L X) := by
  rw [← evalDist_bind_bijective_uniform_cross (vectors d) (vectors d).bijective]
  refine evalDist_bind_congr' _ fun u ↦ ?_
  have he (x y : Bool) : decide (code x = code y) = decide (x = y) := by
    revert x y; decide
  simp only [agreement, form_label, predictor, Equiv.symm_apply_apply, correct,
    map_eq_bind_pure_comp, Function.comp_def, he]

noncomputable def correlation (X : Bits d × Raw) :=
  Span.bias (predictor a K h L X.2) (form X.1)

theorem correlation_eq :
    expectation (joint a χ d) (correlation a K h L) =
      2 * (Pr[= true | High.predict a χ K h L]).toReal - 1 := by
  rw [← probOutput_congr rfl (random_law a χ K h L), ← mean_eq]
  unfold meanVote
  rw [bind_E]
  apply congrArg (expectation _)
  funext X
  exact expectation_congr_evalDist (agreement_law a K h L X) (fun b ↦ (vote b : ℝ))

def solver (m : ℕ) (X : Raw) := Span.recover m (predictor a K h L X) basis

noncomputable def chance (m : ℕ) :=
  expectation (joint a χ d) (fun X ↦ (Pr[= X.1 | solver a K h L m X.2]).toReal)

theorem jensen {A : Type} [Fintype A] (P : ProbComp A) (f : A → ℝ) :
    (expectation P f)^2 ≤ expectation P (fun x ↦ (f x)^2) := by
  let μ := expectation P f
  have ht := mono_E P (f := fun x ↦ 2*μ * f x)
    (g := fun x ↦ (f x)^2 + μ^2) (fun x ↦ by nlinarith [sq_nonneg (f x - μ)])
  rw [expectation_const_mul, expectation_add, expectation_const] at ht
  unfold μ at ht
  linarith

theorem search_bound (m : ℕ) :
    (2 * predictionBias a χ K h L)^2 ≤
      d / (2:ℝ)^m + (4 * 2^m : ℝ) * chance a χ K h L m := by
  have he : (2 * predictionBias a χ K h L)^2 =
      (expectation (joint a χ d) (correlation a K h L))^2 := by
    rw [correlation_eq, predictionBias, mul_pow, sq_abs]
    ring
  rw [he]
  refine (jensen _ _).trans ?_
  unfold chance
  rw [← expectation_const_mul, ← expectation_const (joint a χ d) ((d : ℝ) / 2^m),
    ← expectation_add]
  exact mono_E _ fun X ↦ recovery_bound m (predictor a K h L X.2) (form X.1) basis X.1
    (form_basis X.1)

end FormalProof4FHE.LWE.GSWOneCircular.Query
