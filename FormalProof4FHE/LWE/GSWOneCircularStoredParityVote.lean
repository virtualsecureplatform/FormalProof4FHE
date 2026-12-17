import FormalProof4FHE.LWE.GSWOneCircularStoredParity

/-! # Correlation for a single shared view of every GSW column -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity
open GSWSelfKey Prediction BoundedMoment GSWStoredSecurityView GSWSampling
open Overlap (count parity count_label choose choice_bind agree agreement wrong)

variable {q n m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Tape" => Fin m → ZMod q
local notation "Masks" => Matrix (Fin n) (Fin m) (ZMod q)
variable (K : BatchTranscript (ZMod q) n m → ProbComp Bool)

def attempt (u : Bits n) (j : Fin (n+1)) (X : Raw) :=
  choose (parity j) (probe K u j X) (probe (high a K) u j X)

def oracle (X : Raw) (u : Bits n) := ($ᵗ Fin (n+1)) >>= fun j ↦ attempt a K u j X

noncomputable def gap (P : ProbComp Raw) :=
  (Pr[= true | P >>= K]).toReal - (Pr[= true | P >>= high a K]).toReal

variable (s u : Bits n) (f : Fin m → ZMod q)
local notation "P" => draw χ s f

theorem attempt_mean {r : ℕ} (hq : q = 2^r) (hd : n < 2^a) (j : Fin (n+1)) :
    Span.meanVote (agree (Query.label s u) (P >>= attempt a K u j)) =
      if count s u = j then gap a K P else 0 := by
  have ht := choice_bind P (parity j) (probe K u j) (probe (high a K) u j)
  refine Eq.trans (expectation_congr_evalDist (evalDist_map_eq_of_evalDist_eq ht
    (fun v ↦ decide (v = Query.label s u))) (fun b ↦ (Span.vote b : ℝ))) ?_
  refine (agreement (Query.label s u) (parity j) _ _).trans ?_
  split
  next he =>
    by_cases hj : count s u = j
    · subst j
      rw [ite_eq_left rfl, probOutput_congr rfl (correct χ K s u f),
        probOutput_congr rfl (correct χ (high a K) s u f)]
      rfl
    · rw [ite_eq_right hj, probOutput_congr rfl (cancel a χ K s u f hq hd j hj), sub_self]
  next he =>
    have hj : count s u ≠ j := fun h ↦ he (h ▸ count_label s u)
    rw [ite_eq_right hj, probOutput_congr rfl (cancel a χ K s u f hq hd j hj), sub_self]

theorem fixed_mean {r : ℕ} (hq : q = 2^r) (hd : n < 2^a) :
    Span.meanVote (agree (Query.label s u) (P >>= fun X ↦ oracle a K X u)) =
      gap a K P / ((n:ℝ)+1) := by
  have he : evalDist (P >>= fun X ↦ oracle a K X u) =
      evalDist (($ᵗ Fin (n+1)) >>= fun j ↦ P >>= attempt a K u j) :=
    evalDist_bind_bind_swap _ _ _
  unfold Span.meanVote agree
  rw [expectation_congr_evalDist (evalDist_map_eq_of_evalDist_eq he _), map_bind,
    Span.bind_E, SquaredBias.expectation_uniform_eq_sum_div]
  change (∑ j, Span.meanVote (agree (Query.label s u) (P >>= attempt a K u j))) / _ = _
  simp [attempt_mean a χ K s u f hq hd]

local notation "V" => (Fin n → Span.F₂)

def predictor (X : Raw) (v : V) := oracle a K X ((Query.vectors n).symm v)

noncomputable def correlation (x : Bits n × Raw) :=
  Span.bias (predictor a K x.2) (Query.form x.1)

theorem fixed_correlation {r : ℕ} (hq : q = 2^r) (hd : n < 2^a) (s : Bits n) (f : Fin m → ZMod q) :
    expectation (draw χ s f) (fun X ↦ correlation a K (s,X)) = gap a K (draw χ s f) / (n+1:ℝ) := by
  let G := fun (v : V) X ↦ Span.agreement (predictor a K X) (Query.form s) v
  have he (v : V) : Span.meanVote (draw χ s f >>= G v) = gap a K (draw χ s f) / (n+1:ℝ) := by
    obtain ⟨u,rfl⟩ := (Query.vectors n).surjective v
    have hb (x y : Bool) : decide (Span.code x = Span.code y) = decide (x = y) := by
      revert x y; decide
    rw [← fixed_mean a χ K s u f hq hd]
    simp only [G, Span.agreement, Query.form_label, predictor, Equiv.symm_apply_apply,
      agree, map_eq_bind_pure_comp, Function.comp_def, hb, bind_assoc]
  have hs := evalDist_bind_bind_swap (draw χ s f) ($ᵗ V) (fun X v ↦ G v X)
  change expectation (draw χ s f) (fun X ↦ Span.meanVote (($ᵗ V) >>= fun v ↦ G v X)) = _
  unfold Span.meanVote
  rw [← Span.bind_E, expectation_congr_evalDist hs, Span.bind_E]
  change expectation ($ᵗ V) (fun v ↦ Span.meanVote (draw χ s f >>= G v)) = _
  simp only [he, expectation_const]


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity
