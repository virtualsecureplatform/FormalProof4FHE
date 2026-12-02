module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
@[expose] public section

/-! Draw-log layout of the single native packed ZeroCheck verifier.

Claims, all for `NativeGoldSingleZeroVerifier.execute` started from
`NativeGoldSingleZeroVerifier.initial`:

* `finished_layout`: when the control is `.finished`, the draw log is one
  equality draw, one first-reduction draw, then the draws of the completed
  tail rounds in order.
* `first_request`: every logged draw of purpose `.first` was requested on
  `bindFirst` of the state transcript of some execution prefix, with the
  single first-coins label.
* `round_request`: every logged draw of purpose `.round` was requested on
  `bindRound` of the state transcript of some execution prefix and the head
  message of its packet, with the single round label.

Nothing is claimed about failed runs beyond the two request-origin facts. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroDrawLayout
open NativeGoldSingleZeroVerifier
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Ready Request Draw Purpose CompletedRound Subclaim)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

/-- No draw has completed. -/
def Empty (draws : List Draw) (rounds : List CompletedRound) : Prop :=
  draws = [] ∧ rounds = []

/-- Exactly the equality draw has completed. -/
def Single (draws : List Draw) (rounds : List CompletedRound) : Prop :=
  ∃ equality, draws = [equality] ∧
    (∃ index width vars, equality.request.purpose = .equality index width vars) ∧ rounds = []

/-- The equality draw, the first draw and the tail-round draws, in order. -/
def Full (draws : List Draw) (rounds : List CompletedRound) : Prop :=
  ∃ equality first, draws = equality :: first :: rounds.map CompletedRound.draw ∧
    (∃ index width vars, equality.request.purpose = .equality index width vars) ∧
    (∃ width, first.request.purpose = .first width) ∧
    ∀ entry ∈ rounds, ∃ width packet, entry.draw.request.purpose = .round width packet

def ReadyLayout : Ready → ℕ → List Draw → List CompletedRound → Prop
  | .equality, equalityIndex, draws, rounds => (equalityIndex = 0 ∧ Empty draws rounds) ∨
      (equalityIndex ≠ 0 ∧ Single draws rounds)
  | .first, _, draws, rounds => Single draws rounds
  | .round, _, draws, rounds => Full draws rounds

def RequestLayout : Purpose → List Draw → List CompletedRound → Prop
  | .equality _ _ _, draws, rounds => Empty draws rounds
  | .first _, draws, rounds => Single draws rounds
  | .round _ _, draws, rounds => Full draws rounds

/-- Phase-indexed description of the draw log; vacuous on failed control. -/
def Layout (machine : NativeGoldPackedZeroVerifier.Machine) : Prop :=
  match machine.control with
  | .ready phase => ReadyLayout phase machine.state.equalityIndex machine.draws machine.rounds
  | .sampling request _ => RequestLayout request.purpose machine.draws machine.rounds
  | .finished _ => Full machine.draws machine.rounds
  | .failed _ => True

def PreparedLayout : Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => Layout stopped.inner
  | .inr (bound, request) => RequestLayout request.purpose bound.inner.draws bound.inner.rounds

theorem initial_layout (parent : Transcript) (shape : Shape) (proof : Instance) :
    Layout (initial parent shape proof).inner := by
  unfold initial
  split
  · trivial
  · exact Or.inl ⟨rfl, rfl, rfl⟩

theorem prepare_layout (phase : Ready) (shape : Shape) (proof : Instance) (machine : Machine)
    (previous : ReadyLayout phase machine.inner.state.equalityIndex machine.inner.draws machine.inner.rounds) : PreparedLayout (prepare phase shape proof machine) := by
  cases phase with
  | equality =>
      simp only [prepare]
      split
      · rename_i zero
        split
        · rcases previous with ⟨_, empty⟩ | ⟨nonzero, _⟩
          · exact empty
          · exact (nonzero zero).elim
        · trivial
      · rename_i nonzero
        rcases previous with ⟨zero, _⟩ | ⟨_, single⟩
        · exact (nonzero zero).elim
        · exact single
  | first =>
      simp only [prepare]
      split
      · exact previous
      · trivial
  | round =>
      simp only [prepare]
      split
      · split
        · trivial
        · split
          · trivial
          · exact previous
      · split
        · split
          · split
            · trivial
            · split
              · trivial
              · split
                · exact previous
                · trivial
          · trivial
        · change Layout (NativeGoldPackedZeroVerifier.finish (statement shape) machine.inner)
          unfold NativeGoldPackedZeroVerifier.finish
          split
          · trivial
          · split
            · trivial
            · exact previous

theorem after_layout (proof : NativeGoldPackedZeroWire.Proof) (machine : NativeGoldPackedZeroVerifier.Machine)
    (request : Request) (previous : RequestLayout request.purpose machine.draws machine.rounds) (status : NativeFieldVector.Status) :
    Layout (NativeGoldPackedZeroVerifier.afterField proof machine request status) := by
  cases status with
  | suspended field => exact previous
  | finished coefficients after =>
      rcases request with ⟨purpose, before, label, count⟩
      cases purpose with
      | equality index width tailVars =>
          simp only [NativeGoldPackedZeroVerifier.afterField]
          split
          · trivial
          · refine Or.inr ⟨Nat.succ_ne_zero _, ⟨⟨.equality index width tailVars, before, label, count⟩, coefficients, after⟩,
              ?_, ⟨_, _, _, rfl⟩, previous.2⟩
            change machine.draws ++ [_] = [_]
            rw [previous.1]
            rfl
      | first width =>
          obtain ⟨equality, draws, purpose, rounds⟩ := previous
          simp only [NativeGoldPackedZeroVerifier.afterField]
          split
          · trivial
          · split
            · trivial
            · split
              · trivial
              · refine ⟨equality, ⟨⟨.first width, before, label, count⟩, coefficients, after⟩, ?_, purpose, ⟨_, rfl⟩, ?_⟩
                · change machine.draws ++ [_] = equality :: _ :: machine.rounds.map CompletedRound.draw
                  rw [draws, rounds]
                  rfl
                · intro entry member
                  change entry ∈ machine.rounds at member
                  rw [rounds] at member
                  cases member
      | round width packet =>
          obtain ⟨equality, first, draws, equalityPurpose, firstPurpose, all⟩ := previous
          simp only [NativeGoldPackedZeroVerifier.afterField]
          split
          · trivial
          · split
            · trivial
            · split
              · trivial
              · refine ⟨equality, first, ?_, equalityPurpose, firstPurpose, ?_⟩
                · change machine.draws ++ [_] = equality :: first :: (machine.rounds ++ [_]).map CompletedRound.draw
                  rw [draws, List.map_append]
                  rfl
                · intro entry member
                  change entry ∈ machine.rounds ++ [_] at member
                  rcases List.mem_append.mp member with old | new
                  · exact all entry old
                  · rw [List.mem_singleton.mp new]
                    exact ⟨_, _, rfl⟩

theorem tick_layout (shape : Shape) (proof : Instance) (machine : Machine) (world : World)
    (previous : Layout machine.inner) : Layout (tickExecute shape proof machine world).1.inner := by
  cases control : machine.inner.control with
  | failed error => simpa only [tickExecute, control] using previous
  | finished output => simpa only [tickExecute, control] using previous
  | ready phase =>
      have active : ReadyLayout phase machine.inner.state.equalityIndex machine.inner.draws machine.inner.rounds := by simpa only [Layout, control] using previous
      have valid := prepare_layout phase shape proof machine active
      cases result : prepare phase shape proof machine with
      | inl stopped =>
          rw [result] at valid
          simpa only [tickExecute, control, result, PreparedLayout] using valid
      | inr pair =>
          rcases pair with ⟨bound, request⟩
          rw [result] at valid
          change RequestLayout request.purpose bound.inner.draws bound.inner.rounds at valid
          simp only [tickExecute, control, result, Layout]
          exact valid
  | sampling request field =>
      have active : RequestLayout request.purpose machine.inner.draws machine.inner.rounds := by simpa only [Layout, control] using previous
      simp only [tickExecute, control, afterField]
      exact after_layout (certificate proof) machine.inner request active _

theorem execute_layout (shape : Shape) (proof : Instance) (fuel : ℕ) (machine : Machine) (world : World)
    (previous : Layout machine.inner) : Layout (execute shape proof fuel machine world).1.inner := by
  induction fuel generalizing machine with
  | zero => exact previous
  | succ fuel ih => exact ih _ (tick_layout shape proof machine world previous)

/-- The draw log of a finished run: the equality draw, the first-reduction
draw, then the tail-round draws in order. -/
theorem finished_layout (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    let machine := (execute shape proof fuel (initial parent shape proof) world).1.inner
    ∃ equality first, machine.draws = equality :: first :: machine.rounds.map CompletedRound.draw ∧
      (∃ index width vars, equality.request.purpose = .equality index width vars) ∧
      (∃ width, first.request.purpose = .first width) ∧
      ∀ entry ∈ machine.rounds, ∃ width packet, entry.draw.request.purpose = .round width packet := by
  have layout := execute_layout shape proof fuel (initial parent shape proof) world (initial_layout parent shape proof)
  have full : Full (execute shape proof fuel (initial parent shape proof) world).1.inner.draws
      (execute shape proof fuel (initial parent shape proof) world).1.inner.rounds := by
    simpa only [Layout, finished] using layout
  exact full

/-- Origin of a request issued by `prepare`, by purpose. -/
theorem prepare_request (phase : Ready) (shape : Shape) (proof : Instance) (machine bound : Machine)
    (request : Request) (prepared : prepare phase shape proof machine = .inr (bound, request)) :
    (∀ width, request.purpose = .first width →
      request.before = NativeGoldSingleZeroWire.bindFirst machine.inner.state.transcript proof.first ∧
        request.label = NativeTranscript.utf8 "packed zero atomic first coins v4") ∧
    ∀ width packet, request.purpose = .round width packet →
      ∃ message, packet.messages.val.head? = some message ∧
        request.before = NativeGoldSingleZeroWire.bindRound machine.inner.state.transcript message ∧
        request.label = NativeTranscript.utf8 "packed independent challenges" := by
  cases phase <;> simp only [prepare] at prepared
  all_goals repeat' split at prepared
  all_goals cases prepared
  all_goals refine ⟨fun width purpose => ?_, fun width packet purpose => ?_⟩
  all_goals first
    | (cases purpose; done)
    | exact ⟨rfl, rfl⟩
    | (cases purpose; refine ⟨_, ?_, rfl, rfl⟩; assumption)

/-- A sampling control after a tick was either already sampling the same
request or was just issued by `prepare`. -/
theorem tick_sampling (shape : Shape) (proof : Instance) (machine : Machine) (world : World)
    (request : Request) (field : NativeFieldVector.State)
    (active : (tickExecute shape proof machine world).1.inner.control = .sampling request field) :
    (∃ previous, machine.inner.control = .sampling request previous) ∨
      ∃ phase bound, prepare phase shape proof machine = .inr (bound, request) := by
  cases control : machine.inner.control with
  | finished output =>
      have same : (tickExecute shape proof machine world).1 = machine := by simp only [tickExecute, control]
      rw [same, control] at active
      cases active
  | failed error =>
      have same : (tickExecute shape proof machine world).1 = machine := by simp only [tickExecute, control]
      rw [same, control] at active
      cases active
  | ready phase =>
      cases ready : prepare phase shape proof machine with
      | inl stopped =>
          have preserved := NativeGoldSingleZeroFieldInvariant.prepare_history_shape phase shape proof machine _ ready
          have same : (tickExecute shape proof machine world).1 = stopped := by simp only [tickExecute, control, ready]
          rw [same] at active
          have impossible := preserved.2
          rw [active] at impossible
          exact impossible.elim
      | inr pair =>
          rcases pair with ⟨bound, issued⟩
          simp only [tickExecute, control, ready] at active
          cases active
          exact Or.inr ⟨phase, bound, ready⟩
  | sampling issued previous =>
      simp only [tickExecute, control, afterField] at active
      cases status : (NativeFieldVector.driveExecute NativeFields.goldilocksModulus 1 previous world).1 with
      | suspended next =>
          rw [status] at active
          simp only [NativeGoldPackedZeroVerifier.afterField] at active
          cases active
          exact Or.inl ⟨previous, rfl⟩
      | finished next after =>
          rw [status] at active
          have impossible := (NativeGoldPackedZeroFieldInvariant.after_finished
            (certificate proof) machine.inner issued next after).2.1
          rw [active] at impossible
          exact impossible.elim

/-- Every sampling request of the initialized execution was issued by
`prepare` on the machine of some execution prefix. -/
theorem sampling_origin (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (request : Request) (field : NativeFieldVector.State)
    (active : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .sampling request field) :
    ∃ tick phase bound, prepare phase shape proof (execute shape proof tick (initial parent shape proof) world).1 =
      .inr (bound, request) := by
  induction fuel generalizing field with
  | zero =>
      change (initial parent shape proof).inner.control = _ at active
      unfold initial at active
      split at active <;> cases active
  | succ fuel ih =>
      have next : (execute shape proof (fuel + 1) (initial parent shape proof) world).1 =
          (tickExecute shape proof (execute shape proof fuel (initial parent shape proof) world).1 world).1 := by
        rw [execute_add]
        rfl
      rw [next] at active
      rcases tick_sampling shape proof _ world request field active with ⟨previous, earlier⟩ | ⟨phase, bound, prepared⟩
      · exact ih previous earlier
      · exact ⟨fuel, phase, bound, prepared⟩

/-- A logged first-reduction draw was requested on the single first binding
of an actual prefix transcript, under the single first-coins label. -/
theorem first_request (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (draw : Draw) (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (width : ℕ) (purpose : draw.request.purpose = .first width) :
    ∃ tick, draw.request.before = NativeGoldSingleZeroWire.bindFirst
        (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript proof.first ∧
      draw.request.label = NativeTranscript.utf8 "packed zero atomic first coins v4" := by
  obtain ⟨completed, _, _, field, active⟩ :=
    NativeGoldSingleZeroFieldInvariant.draw_completion_tick world parent shape proof fuel draw member
  obtain ⟨tick, phase, bound, prepared⟩ := sampling_origin parent shape proof completed world draw.request field active
  exact ⟨tick, (prepare_request phase shape proof _ bound draw.request prepared).1 width purpose⟩

/-- A logged tail-round draw was requested on the single round binding of an
actual prefix transcript and the head message of its packet. -/
theorem round_request (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (draw : Draw) (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws)
    (width : ℕ) (packet : NativeGoldPackedZeroWire.RoundPacket) (purpose : draw.request.purpose = .round width packet) :
    ∃ tick message, packet.messages.val.head? = some message ∧
      draw.request.before = NativeGoldSingleZeroWire.bindRound
        (execute shape proof tick (initial parent shape proof) world).1.inner.state.transcript message ∧
      draw.request.label = NativeTranscript.utf8 "packed independent challenges" := by
  obtain ⟨completed, _, _, field, active⟩ :=
    NativeGoldSingleZeroFieldInvariant.draw_completion_tick world parent shape proof fuel draw member
  obtain ⟨tick, phase, bound, prepared⟩ := sampling_origin parent shape proof completed world draw.request field active
  obtain ⟨message, established⟩ :=
    (prepare_request phase shape proof _ bound draw.request prepared).2 width packet purpose
  exact ⟨tick, message, established⟩

end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroDrawLayout
