module
public import FormalProof4FHE.HasteBoots.WhirCertificateLimit

@[expose] public section
/-! On a fixed shared oracle tape, revisiting a suspended state precludes
any later return. Only paths with distinct states can still finish. -/
namespace FormalProof4FHE.HasteBoots.WhirOpenPath
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case)
open WhirLifetimeSearch (prefixAt output persists)
open WhirCertificateInterval (pending failed lower failed_mass)
open WhirForcedLifetime (uncertified missed)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → OracleMachine.Command S Case) (start : S)

theorem resume {i j : ℕ} {w : World}
    (same : output step start i w = output step start j w) (k : ℕ) :
    output step start (i+k) w = output step start (j+k) w := by
  unfold output prefixAt at *
  rw [OracleMachine.take_resume,OracleMachine.take_resume step j,
    OracleProgram.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind,
    ObservationReplay.run_bind]
  simp only [same]

def openAt (q : ℕ) : Set World :=
  {w | w ∈ pending step start q ∧
    Function.Injective (fun i : Fin (q+1) => output step start i.val w)}

theorem distinct {n q : ℕ} {w : World} {c : Case}
    (returns : output step start n w = .inr c) (wait : w ∈ pending step start q) :
    w ∈ openAt step start q := by
  have ex : ∃ i, output step start i w = .inr c := ⟨n,returns⟩
  have first := Nat.find_spec ex
  have late : q < Nat.find ex := by
    by_contra! le
    obtain ⟨s,h⟩ := wait
    cases h.symm.trans (persists step start le w first)
  have diff (i j : Fin (q+1)) (lt : i < j)
      (same : output step start i.val w = output step start j.val w) : False := by
    have h := resume step start same (Nat.find ex - j.val)
    rw [Nat.add_sub_of_le (by omega : j.val ≤ Nat.find ex),first] at h
    exact (Nat.find_min ex (show i.val + (Nat.find ex - j.val) < Nat.find ex by omega)) h
  refine ⟨wait,fun i j h => ?_⟩
  exact le_antisymm (le_of_not_gt fun lt => diff j i lt h.symm)
    (le_of_not_gt fun lt => diff i j lt h)

theorem decreasing : Antitone (openAt step start) := by
  rintro i j le w ⟨wait,inj⟩
  refine ⟨WhirCertificateLimit.decreasing step start le wait,?_⟩
  intro a b h
  exact Fin.ext (congrArg (@Fin.val (j+1))
    (inj (a₁ := a.castLE (Nat.succ_le_succ le)) (a₂ := b.castLE (Nat.succ_le_succ le)) h))

theorem cover (q : ℕ) :
    uncertified step start ⊆ failed step start q ∪ openAt step start q := by
  rw [WhirCertificateEvent.exact_event]
  intro w m
  rcases WhirCertificateInterval.cover step start q m with f|wait
  · exact Or.inl f
  obtain ⟨n,c,h,_⟩ := m
  exact Or.inr (distinct step start h wait)

/-- Closing all paths needs no termination proof. -/
theorem stable {q : ℕ} (closed : openAt step start q = ∅) {n : ℕ} {w : World} {c : Case}
    (h : output step start n w = .inr c) : output step start q w = .inr c := by
  rcases le_total n q with le|le
  · exact persists step start le w h
  cases hq : output step start q w with
  | inl s =>
    have m := distinct step start h (q := q) ⟨s,hq⟩
    rw [closed] at m
    exact m.elim
  | inr d => exact (persists step start le w hq).symm.trans h

theorem exact {q : ℕ} (closed : openAt step start q = ∅) :
    law (uncertified step start) = lower step start q := by
  apply le_antisymm _ (WhirCertificateInterval.interval step start q).1
  have sub := cover step start q
  rw [closed,Set.union_empty] at sub
  exact (measure_mono sub).trans_eq (failed_mass step start q)

theorem finite [Fintype S] : openAt step start (Fintype.card S) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨wait,inj⟩
  have state (i : Fin (Fintype.card S + 1)) :
      ∃ s, output step start i.val w = .inl s :=
    WhirCertificateLimit.decreasing step start (Nat.le_of_lt_succ i.isLt) wait
  choose f hf using state
  have inject : Function.Injective f := by
    intro i j eq
    exact inj ((hf i).trans ((congrArg Sum.inl eq).trans (hf j).symm))
  simpa using Fintype.card_le_of_injective f inject

theorem finite_exact [Fintype S] :
    law (uncertified step start) = lower step start (Fintype.card S) :=
  exact step start (finite step start)

/-- The same closure test suffices for the coarser case charges,
which do not require enumerating recovery failures. -/
theorem charged {q : ℕ} (closed : openAt step start q = ∅)
    (budget : WhirCaseUnion.average step start q ≤ 4096) :
    law (uncertified step start) ≤ 1 / 2^80 := by
  apply WhirReplayPool.risk
  refine (lintegral_mono ?_).trans ((WhirCaseUnion.prefix_bound step start q).trans budget)
  intro w
  refine iSup_le fun n => Finset.sum_le_sum_of_subset ?_
  intro c m
  obtain ⟨r,hr,h⟩ := (WhirReplayPool.member step start n w c).mp m
  exact (WhirReplayPool.member step start q w c).mpr ⟨r,hr,stable step start closed h⟩

theorem finite_charged [Fintype S]
    (budget : WhirCaseUnion.average step start (Fintype.card S) ≤ 4096) :
    law (uncertified step start) ≤ 1 / 2^80 :=
  charged step start (finite step start) budget

end
end FormalProof4FHE.HasteBoots.WhirOpenPath
