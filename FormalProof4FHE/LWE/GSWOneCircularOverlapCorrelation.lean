import FormalProof4FHE.LWE.GSWOneCircularOverlapVote

/-! # The whole-table advantage as the mean parity correlation -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Overlap
open Prediction Recycle BoundedMoment

variable {q d : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "V" => (Fin d → Span.F₂)

def predictor (X : Raw) (v : V) := oracle a K X ((Query.vectors d).symm v)

noncomputable def correlation (x : Bits d × Raw) :=
  Span.bias (predictor a K x.2) (Query.form x.1)

theorem fixed_correlation {r : ℕ} (hq : q = 2^r) (hd : d < 2^a) (s : Bits d) (f : Vec q N) :
    expectation (draw a s f) (fun X ↦ correlation a K (s,X)) = gap a K (draw a s f) / (d+1:ℝ) := by
  let G := fun (v : V) X ↦ Span.agreement (predictor a K X) (Query.form s) v
  have he (v : V) : Span.meanVote (draw a s f >>= G v) = gap a K (draw a s f) / (d+1:ℝ) := by
    obtain ⟨u,rfl⟩ := (Query.vectors d).surjective v
    have hb (x y : Bool) : decide (Span.code x = Span.code y) = decide (x = y) := by
      revert x y; decide
    rw [← fixed_mean a K s u f hq hd]
    simp only [G, Span.agreement, Query.form_label, predictor, Equiv.symm_apply_apply,
      agree, map_eq_bind_pure_comp, Function.comp_def, hb, bind_assoc]
  have hs := evalDist_bind_bind_swap (draw a s f) ($ᵗ V) (fun X v ↦ G v X)
  change expectation (draw a s f) (fun X ↦ Span.meanVote (($ᵗ V) >>= fun v ↦ G v X)) = _
  unfold Span.meanVote
  rw [← Span.bind_E, expectation_congr_evalDist hs, Span.bind_E]
  change expectation ($ᵗ V) (fun v ↦ Span.meanVote (draw a s f >>= G v)) = _
  simp only [he, expectation_const]

theorem mix {A : Type} [Fintype A] (P : ProbComp A) (F : A → ProbComp Raw) :
    gap a K (P >>= F) = expectation P (fun x ↦ gap a K (F x)) := by
  unfold gap
  rw [bind_assoc, bind_assoc, PartialSearch.event, PartialSearch.event, SquaredBias.expectation_sub]

theorem div_E {A : Type} [Fintype A] (P : ProbComp A) (f : A → ℝ) (z : ℝ) :
    expectation P (fun x ↦ f x / z) = expectation P f / z := by
  simp only [expectation, ← mul_div_assoc, Finset.sum_div]

theorem correlation_eq {r : ℕ} (hq : q = 2^r) (hd : d < 2^a) :
    expectation (Query.joint a χ d) (correlation a K) =
      gap a K (Triangle.source a χ d) / (d+1:ℝ) := by
  have hj : Query.joint a χ d = (do
      let s ← $ᵗ Bits d
      let f ← ProbComp.sampleIID N χ
      (fun X ↦ (s,X)) <$> draw a s f) := by
    simp only [Query.joint, draw, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  have ht : Triangle.source a χ d = (do
      let s ← $ᵗ Bits d
      let f ← ProbComp.sampleIID N χ
      draw a s f) := by
    simp only [Triangle.source, draw, Query.fixed, map_eq_bind_pure_comp, Function.comp_def]
  rw [hj, ht]
  simp only [Span.bind_E, expectation_map, fixed_correlation a K hq hd, div_E, mix]

noncomputable def bias := |expectation (Query.joint a χ d) (correlation a K)|

theorem comparison {r : ℕ} (hq : q = 2^r) (hd : d < 2^a) :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) -
       (d+1:ℝ) * bias a χ K| ≤
      LearningWithErrors.realAdvantage (binary d N χ) (High.reduction a K) := by
  rw [bias, correlation_eq a χ K hq hd, abs_div, abs_of_pos (by positivity : 0 < (d+1:ℝ)),
    mul_div_cancel₀ _ (by positivity), advantage_eq_boolDistAdvantage]
  unfold gap ProbComp.boolDistAdvantage
  rw [← probOutput_congr rfl (High.finish a χ K), probOutput_congr rfl (High.uniform_law a χ K)]
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left]; exact le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.Overlap
