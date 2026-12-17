import FormalProof4FHE.LWE.GSWOneCircularOverlapLaw

/-! # Predicting a parity with one observer call, independent of the number of rows -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Overlap
open Prediction Recycle BinaryGuessCheck BoundedMoment

variable {q d : ℕ} [NeZero q] (a : ℕ)
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def choose (p : Bool) (A B : ProbComp Bool) :=
  if p then signedChoice A B else signedChoice B A

theorem choice_bind {α : Type} (P : ProbComp α) (p : Bool) (A B : α → ProbComp Bool) :
    evalDist (P >>= fun x ↦ choose p (A x) (B x)) =
      evalDist (choose p (P >>= A) (P >>= B)) := by
  cases p <;> exact evalDist_bind_signedChoice _ _ _

def agree (b : Bool) (P : ProbComp Bool) := (fun v ↦ decide (v = b)) <$> P

theorem agreement (b p : Bool) (A B : ProbComp Bool) :
    Span.meanVote (agree b (choose p A B)) =
      if p = b then (Pr[= true | A]).toReal - (Pr[= true | B]).toReal
      else (Pr[= true | B]).toReal - (Pr[= true | A]).toReal := by
  have eq (b : Bool) (P : ProbComp Bool) :
      Span.meanVote (agree b P) = if b then Span.meanVote P else -Span.meanVote P := by
    unfold Span.meanVote agree
    rw [expectation_map]
    cases b <;> simp [expectation, Span.vote]; ring
  rw [eq]
  cases b <;> cases p <;> simp [choose, Span.mean_eq, probOutput_true_signedChoice] <;> ring

def attempt (u : Bits d) (j : Fin (d+1)) (X : Raw) :=
  choose (parity j) (probe K u j X) (probe (High.reduction a K) u j X)

def oracle (X : Raw) (u : Bits d) := ($ᵗ Fin (d+1)) >>= fun j ↦ attempt a K u j X

noncomputable def gap (P : ProbComp Raw) :=
  (Pr[= true | P >>= K]).toReal - (Pr[= true | P >>= High.reduction a K]).toReal

variable (s u : Bits d) (f : Vec q (d.choose 2))
local notation "P" => draw a s f

theorem attempt_mean {r : ℕ} (hq : q = 2^r) (hd : d < 2^a) (j : Fin (d+1)) :
    Span.meanVote (agree (Query.label s u) (P >>= attempt a K u j)) =
      if count s u = j then gap a K P else 0 := by
  have ht := choice_bind P (parity j) (probe K u j) (probe (High.reduction a K) u j)
  refine Eq.trans (expectation_congr_evalDist (evalDist_map_eq_of_evalDist_eq ht
    (fun v ↦ decide (v = Query.label s u))) (fun b ↦ (Span.vote b : ℝ))) ?_
  refine (agreement (Query.label s u) (parity j) _ _).trans ?_
  split
  next he =>
    by_cases hj : count s u = j
    · subst j
      rw [ite_eq_left rfl, probOutput_congr rfl (correct a K s u f),
        probOutput_congr rfl (correct a (High.reduction a K) s u f)]
      rfl
    · rw [ite_eq_right hj, probOutput_congr rfl (cancel a K s u f hq hd j hj), sub_self]
  next he =>
    have hj : count s u ≠ j := fun h ↦ he (h ▸ count_label s u)
    rw [ite_eq_right hj, probOutput_congr rfl (cancel a K s u f hq hd j hj), sub_self]

theorem fixed_mean {r : ℕ} (hq : q = 2^r) (hd : d < 2^a) :
    Span.meanVote (agree (Query.label s u) (P >>= fun X ↦ oracle a K X u)) =
      gap a K P / ((d:ℝ)+1) := by
  have he : evalDist (P >>= fun X ↦ oracle a K X u) =
      evalDist (($ᵗ Fin (d+1)) >>= fun j ↦ P >>= attempt a K u j) :=
    evalDist_bind_bind_swap _ _ _
  unfold Span.meanVote agree
  rw [expectation_congr_evalDist (evalDist_map_eq_of_evalDist_eq he _), map_bind,
    Span.bind_E, SquaredBias.expectation_uniform_eq_sum_div]
  change (∑ j, Span.meanVote (agree (Query.label s u) (P >>= attempt a K u j))) / _ = _
  simp [attempt_mean a K s u f hq hd]

end FormalProof4FHE.LWE.GSWOneCircular.Overlap
