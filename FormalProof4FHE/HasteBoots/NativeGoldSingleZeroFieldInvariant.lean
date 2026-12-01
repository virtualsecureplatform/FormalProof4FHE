module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
@[expose] public section

/-! Canonical samples, original typed headers, rejected byte retention and
receipt coherence of the actual single ZeroCheck execution. Shared collector
lemmas are reused for the same arithmetic state and actual single requests. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant
open NativeGoldSingleZeroVerifier
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Ready Request Draw)
open NativeGoldPackedZeroFieldInvariant (Valid AllDraws)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

def PreparedValid (world : World) : Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => Valid world stopped.inner
  | .inr (bound,_) => AllDraws world bound.inner

theorem initial_valid (world : World) (parent : Transcript) (shape : Shape) (proof : Instance) :
    Valid world (initial parent shape proof).inner := by
  unfold initial
  split <;> simp only [Valid,AllDraws,List.not_mem_nil,false_implies,implies_true,and_self]

theorem prepare_valid (world : World) (phase : Ready) (shape : Shape) (proof : Instance) (machine : Machine)
    (previous : AllDraws world machine.inner) : PreparedValid world (prepare phase shape proof machine) := by
  cases phase with
  | equality =>
      simp only [prepare]
      split
      · split
        · exact previous
        · exact ⟨previous,trivial⟩
      · exact ⟨previous,trivial⟩
  | first =>
      simp only [prepare]
      split
      · exact previous
      · exact ⟨previous,trivial⟩
  | round =>
      simp only [prepare]
      split
      · split
        · exact ⟨previous,trivial⟩
        · split <;> exact ⟨previous,trivial⟩
      · split
        · split
          · split
            · exact ⟨previous,trivial⟩
            · split
              · exact ⟨previous,trivial⟩
              · split
                · exact previous
                · exact ⟨previous,trivial⟩
          · exact ⟨previous,trivial⟩
        · exact NativeGoldPackedZeroFieldInvariant.finish_valid world (statement shape) machine.inner previous

theorem tick_valid (world : World) (shape : Shape) (proof : Instance) (machine : Machine)
    (previous : Valid world machine.inner) : Valid world (tickExecute shape proof machine world).1.inner := by
  cases control : machine.inner.control with
  | finished output => simpa only [tickExecute,control] using previous
  | failed error => simpa only [tickExecute,control] using previous
  | ready phase =>
      have valid := prepare_valid world phase shape proof machine previous.1
      cases result : prepare phase shape proof machine with
      | inl stopped =>
          rw [result] at valid
          simpa only [tickExecute,control,result,PreparedValid] using valid
      | inr pair =>
          rcases pair with ⟨bound,request⟩
          rw [result] at valid
          change AllDraws world bound.inner at valid
          simp only [tickExecute,control,result]
          exact ⟨valid,NativeGoldPackedZeroFieldInvariant.field_initial world request⟩
  | sampling request field =>
      have active : NativeGoldPackedZeroFieldInvariant.FieldValid world request field := by simpa only [control] using previous.2
      have next := NativeGoldPackedZeroFieldInvariant.drive_valid world request field active 1
      simp only [tickExecute,control,afterField]
      exact NativeGoldPackedZeroFieldInvariant.after_valid world (certificate proof) machine.inner request previous.1 _ next

theorem execute_valid (world : World) (shape : Shape) (proof : Instance) (fuel : ℕ) (machine : Machine)
    (previous : Valid world machine.inner) : Valid world (execute shape proof fuel machine world).1.inner := by
  induction fuel generalizing machine with
  | zero => exact previous
  | succ fuel ih => exact ih _ (tick_valid world shape proof machine previous)

theorem initialized (world : World) (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) :
    Valid world (execute shape proof fuel (initial parent shape proof) world).1.inner :=
  execute_valid world shape proof fuel _ (initial_valid world parent shape proof)

theorem completed_draw (world : World) (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ)
    (draw : Draw) (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws) :
    NativeGoldPackedZeroFieldInvariant.DrawValid world draw ∧
      (draw.coefficients.values.map NativePrimeRequest.goldWord).length = draw.request.count.val ∧
      ∀ value ∈ draw.coefficients.values, (NativePrimeRequest.goldWord value).val = value ∧
        (NativePrimeRequest.goldWord value).val < NativeFields.goldilocksModulus := by
  have valid := (initialized world parent shape proof fuel).1 draw member
  refine ⟨valid,?_,?_⟩
  · simp only [List.length_map]
    have count := valid.1.1
    rw [valid.2.1,zero_add] at count
    exact count
  · intro value present
    have bound := valid.1.2.1 value present
    exact ⟨NativePrimeRequest.goldWord_exact value bound,by rw [NativePrimeRequest.goldWord_exact value bound]; exact bound⟩

open NativeGoldPackedZeroFieldInvariant (HistoryValid fieldPhase)

theorem prepare_history_shape (phase : Ready) (shape : Shape) (proof : Instance) (machine : Machine)
    (result : Machine ⊕ (Machine × Request)) (prepared : prepare phase shape proof machine = result) :
    match result with
    | .inl stopped => stopped.inner.draws = machine.inner.draws ∧
        (match stopped.inner.control with | .sampling _ _ => False | _ => True)
    | .inr (bound, _) => bound.inner.draws = machine.inner.draws := by
  cases phase <;> simp only [prepare] at prepared
  all_goals repeat' first | (cases prepared; exact ⟨rfl, True.intro⟩) | (cases prepared; rfl) | split at prepared
  all_goals cases prepared
  all_goals simp only [NativeGoldPackedZeroVerifier.finish]
  all_goals repeat' first | exact ⟨rfl, True.intro⟩ | split

theorem tick_history (world : World) (shape : Shape) (proof : Instance) (machine : Machine)
    (history : List NativeTranscript.Observation) (valid : HistoryValid world machine.inner history) :
    HistoryValid world (tickExecute shape proof machine world).1.inner
      (history ++ (tickExecute shape proof machine world).2) := by
  cases control : machine.inner.control with
  | finished output => simpa only [tickExecute, control, List.append_nil] using valid
  | failed error => simpa only [tickExecute, control, List.append_nil] using valid
  | sampling request field =>
      exact (by
        simpa only [tickExecute, control, afterField] using
          NativeGoldPackedZeroFieldInvariant.drive_history world (certificate proof)
            machine.inner request field history control valid)
  | ready phase =>
      cases ready : prepare phase shape proof machine with
      | inl stopped =>
          have preserved := prepare_history_shape phase shape proof machine _ ready
          simp only [tickExecute, control, ready, List.append_nil]
          refine ⟨fun draw member => valid.1 draw (preserved.1 ▸ member), ?_⟩
          cases stoppedControl : stopped.inner.control
          case sampling =>
            have impossible := preserved.2
            rw [stoppedControl] at impossible
            exact impossible.elim
          all_goals trivial
      | inr pair =>
          rcases pair with ⟨bound, request⟩
          have preserved := prepare_history_shape phase shape proof machine _ ready
          simp only [tickExecute, control, ready]
          refine ⟨fun draw member => ?_, ?_⟩
          · have old := valid.1 draw (preserved ▸ member)
            exact ⟨NativeFieldCollectorLogs.mono old.1 (List.sublist_append_left _ _),
              List.mem_append_left _ old.2⟩
          · exact NativeFieldCollectorLogs.initial NativeFields.goldilocksModulus
              (fieldPhase request) request.count.val world _

theorem execute_history (world : World) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (machine : Machine) (history : List NativeTranscript.Observation)
    (valid : HistoryValid world machine.inner history) :
    HistoryValid world (execute shape proof fuel machine world).1.inner
      (history ++ (execute shape proof fuel machine world).2) := by
  induction fuel generalizing machine history with
  | zero => simpa only [execute, List.append_nil] using valid
  | succ fuel ih =>
      simpa only [execute, List.append_assoc] using
        ih _ _ (tick_history world shape proof machine history valid)

theorem initialized_history (world : World) (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) :
    HistoryValid world (execute shape proof fuel (initial parent shape proof) world).1.inner
      (execute shape proof fuel (initial parent shape proof) world).2 := by
  have empty : HistoryValid world (initial parent shape proof).inner [] := by
    unfold initial
    split <;> simp [HistoryValid]
  simpa only [List.nil_append] using
    execute_history world shape proof fuel (initial parent shape proof) [] empty

private theorem tick_draws (world : World) (shape : Shape) (proof : Instance) (machine : Machine) :
    let next := (tickExecute shape proof machine world).1
    next.inner.draws = machine.inner.draws ∨
      ∃ draw, next.inner.draws = machine.inner.draws ++ [draw] ∧
        next.inner.state.transcript = draw.after ∧
        ∃ field, machine.inner.control = .sampling draw.request field := by
  dsimp only
  cases control : machine.inner.control with
  | finished output => exact Or.inl (by simp only [tickExecute, control])
  | failed error => exact Or.inl (by simp only [tickExecute, control])
  | ready phase =>
      cases ready : prepare phase shape proof machine with
      | inl stopped =>
          exact Or.inl (by simpa only [tickExecute, control, ready] using
            (prepare_history_shape phase shape proof machine _ ready).1)
      | inr pair =>
          rcases pair with ⟨bound, request⟩
          exact Or.inl (by simpa only [tickExecute, control, ready] using
            prepare_history_shape phase shape proof machine _ ready)
  | sampling request field =>
      simp only [tickExecute, control, afterField]
      cases status : (NativeFieldVector.driveExecute NativeFields.goldilocksModulus 1 field world).1 with
      | suspended next => exact Or.inl rfl
      | finished next after =>
          have established := NativeGoldPackedZeroFieldInvariant.after_finished
            (certificate proof) machine.inner request next after
          exact Or.inr ⟨⟨request, next, after⟩, established.1, established.2.2, field, rfl⟩

/-- The chronological draw list grows only by appending new receipts. -/
theorem execute_draws_prefix (world : World) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (machine : Machine) :
    machine.inner.draws <+: (execute shape proof fuel machine world).1.inner.draws := by
  induction fuel generalizing machine with
  | zero => exact ⟨[], List.append_nil _⟩
  | succ fuel ih =>
    have tick : machine.inner.draws <+: (tickExecute shape proof machine world).1.inner.draws := by
      rcases tick_draws world shape proof machine with unchanged | ⟨draw, appended, _, _⟩
      · rw [unchanged]
      · exact ⟨[draw], appended.symm⟩
    exact tick.trans (ih _)

/-- Draw indices cannot move backward as the initialized execution advances. -/
theorem draw_count_mono (world : World) (parent : Transcript) (shape : Shape)
    (proof : Instance) {early late : ℕ} (ordered : early ≤ late) :
    (execute shape proof early (initial parent shape proof) world).1.inner.draws.length ≤
      (execute shape proof late (initial parent shape proof) world).1.inner.draws.length := by
  rw [← Nat.add_sub_of_le ordered, execute_add]
  exact (execute_draws_prefix world shape proof (late - early)
    (execute shape proof early (initial parent shape proof) world).1).length_le

/-- The draw at a given index was appended when exactly that many draws
were already recorded. Its request was active just before completion. -/
theorem indexed_draw_completion_tick (world : World) (parent : Transcript) (shape : Shape)
    (proof : Instance) (fuel ordinal : ℕ) (draw : Draw)
    (found : (execute shape proof fuel (initial parent shape proof) world).1.inner.draws[ordinal]? = some draw) :
    ∃ tick < fuel,
      (execute shape proof tick (initial parent shape proof) world).1.inner.draws.length = ordinal ∧
      (execute shape proof (tick + 1) (initial parent shape proof) world).1.inner.state.transcript = draw.after ∧
      ∃ field, (execute shape proof tick (initial parent shape proof) world).1.inner.control =
        .sampling draw.request field := by
  induction fuel with
  | zero =>
    simp only [execute, initial] at found
    split at found <;> simp at found
  | succ fuel ih =>
    let earlier := (execute shape proof fuel (initial parent shape proof) world).1
    have step := tick_draws world shape proof earlier
    have next : (execute shape proof (fuel + 1) (initial parent shape proof) world).1 =
        (tickExecute shape proof earlier world).1 := by
      rw [execute_add]
      rfl
    change (execute shape proof (fuel + 1) (initial parent shape proof) world).1.inner.draws[ordinal]? = some draw at found
    rw [next] at found
    rcases step with unchanged | ⟨latest, appended, after, active⟩
    · rw [unchanged] at found
      obtain ⟨tick, early, index, recorded, current⟩ := ih found
      exact ⟨tick, Nat.lt_succ_of_lt early, index, recorded, current⟩
    · rw [appended] at found
      by_cases old : ordinal < earlier.inner.draws.length
      · rw [List.getElem?_append_left old] at found
        obtain ⟨tick, early, index, recorded, current⟩ := ih found
        exact ⟨tick, Nat.lt_succ_of_lt early, index, recorded, current⟩
      · have inside := (List.getElem?_eq_some_iff.mp found).1
        simp only [List.length_append, List.length_singleton] at inside
        have atEnd : ordinal = earlier.inner.draws.length := by omega
        rw [List.getElem?_append_right (Nat.le_of_not_gt old), atEnd, Nat.sub_self,
          List.getElem?_cons_zero] at found
        cases Option.some.inj found
        exact ⟨fuel, Nat.lt_succ_self _, atEnd.symm, next ▸ after, active⟩

/-- Each stored draw has an actual tick that finishes its active request
and installs its receipt transcript. -/
theorem draw_completion_tick (world : World) (parent : Transcript) (shape : Shape)
    (proof : Instance) (fuel : ℕ) (draw : Draw)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws) :
    ∃ tick < fuel,
      (execute shape proof (tick + 1) (initial parent shape proof) world).1.inner.state.transcript = draw.after ∧
      ∃ field, (execute shape proof tick (initial parent shape proof) world).1.inner.control =
        .sampling draw.request field := by
  obtain ⟨ordinal, found⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨tick, early, _, recorded, active⟩ :=
    indexed_draw_completion_tick world parent shape proof fuel ordinal draw found
  exact ⟨tick, early, recorded, active⟩

end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant
