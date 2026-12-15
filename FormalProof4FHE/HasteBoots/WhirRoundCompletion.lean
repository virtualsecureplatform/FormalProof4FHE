module
public import FormalProof4FHE.HasteBoots.WhirRoundSequence

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundCompletion
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirGroundQueries (answer failed valid)
open WhirRoundSequence
open WhirPriorQueries (done)
open WhirPowRetries (any_seed)
open scoped Classical
noncomputable section

theorem stopped_eq (plan : Schedule) (w : World) :
    answer (stopped plan) w =
      let s := answer (total plan) w
      if s.complete then some s else none := by
  induction plan with
  | begin => exact (ite_eq_left trivial).symm
  | add past c ih =>
    rw [stopped,value,ih,total,extended,prefix_value]
    by_cases yes : (answer (total past) w).complete
    · rw [ite_eq_left yes]
      dsimp only
      rw [attempt,value]
      by_cases ok : done (answer (grinding c (answer (total past) w)) w)
      · rw [ite_eq_left ok,value,finish,value]
        simp only [advance,yes,ok,and_self,ite_true]
        rfl
      · rw [ite_eq_right ok]
        simp only [advance,ok,and_false,ite_false]
        rfl
    · rw [ite_eq_right yes]
      simp only [advance,yes,false_and,ite_false]
      rfl

def exception := any_seed 17 (2^17 * 385) ∪ any_seed 18 (2^18 * 385)

set_option exponentiation.threshold 512 in
theorem one (b : ℕ) (grind : b = 17 ∨ b = 18) :
    law (any_seed b (2^b * 385)) ≤ 1 / 2^129 := by
  refine (WhirPowRetries.uniform b grind _ (by rcases grind with rfl | rfl <;> decide)).trans ?_
  refine (mul_le_mul_of_nonneg_left (WhirPowRetries.exhaustion_bound b grind _ 385 le_rfl)
    zero_le).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem negligible : law exception ≤ 1 / 2^128 := by
  refine (measure_union_le _ _).trans ((add_le_add (one 17 (.inl rfl)) (one 18 (.inr rfl))).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add]
  norm_num

theorem succeeds (c : Round) (s : State) (w : World) (ok : w ∉ exception) :
    done (answer (grinding c s) w) := by
  rw [grinding,value]
  let tr := answer (prepare c s) w
  intro no
  have bad : w ∈ any_seed c.b (2^c.b * 385) :=
    ⟨(WhirJointQueries.seedPhase tr w).run.1,challenge_length _ _ _ _,
      (failed c.b tr (fuel c) w).mp no⟩
  rcases c.grind with h|h
  · rw [h] at bad
    exact ok (.inl bad)
  rw [h] at bad
  exact ok (.inr bad)

theorem complete (plan : Schedule) (w : World) (ok : w ∉ exception) :
    (answer (total plan) w).complete := by
  induction plan with
  | begin => trivial
  | add past c ih =>
    rw [total,extended,prefix_value]
    exact ⟨ih,succeeds c _ w ok⟩

theorem outside (plan : Schedule) (w : World) (ok : w ∉ exception) :
    answer (stopped plan) w = some (answer (total plan) w) := by
  rw [stopped_eq]
  exact ite_eq_left (complete plan w ok)

theorem simultaneous :
    law {w | ∃ plan : Schedule, answer (stopped plan) w = none} ≤ 1 / 2^128 := by
  refine (measure_mono ?_).trans negligible
  rintro w ⟨plan,h⟩
  by_contra ok
  rw [outside plan w ok] at h
  contradiction

def retainedEvent (plan : Schedule) (e : State → Prop) : Set World :=
  {w | ∃ s, answer (stopped plan) w = some s ∧ e s}

theorem subset (plan : Schedule) (e : State → Prop) :
    retainedEvent plan e ⊆ {w | e (answer (total plan) w)} := by
  rintro w ⟨s,hs,ok⟩
  rw [stopped_eq] at hs
  dsimp only at hs
  split at hs
  next => exact show e (answer (total plan) w) from (Option.some.inj hs).symm ▸ ok
  next => contradiction

theorem compare (plan : Schedule) (e : State → Prop) :
    law (retainedEvent plan e) ≤ law {w | e (answer (total plan) w)} ∧
    law {w | e (answer (total plan) w)} ≤ law (retainedEvent plan e) + 1 / 2^128 := by
  refine ⟨measure_mono (subset plan e),?_⟩
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl negligible))
  intro w h
  by_cases m : w ∈ exception
  · exact .inr m
  exact .inl ⟨_,outside plan w m,h⟩

end
end FormalProof4FHE.HasteBoots.WhirRoundCompletion
