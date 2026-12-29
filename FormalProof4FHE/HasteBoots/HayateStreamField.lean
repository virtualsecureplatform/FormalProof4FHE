module
public import FormalProof4FHE.HasteBoots.HayateRetries

@[expose] public section
/-!
# The field reader as a partial function of an unbounded stream

A completed execution uses its actual finite prefix. A stream
that supplies too few canonical candidates has no result. The
digest for the receipt uses a second input, so only collection
is performed in the first transition.
-/
namespace FormalProof4FHE.HasteBoots.HayateStreamField

open InputIndexedOracle (World Input shake bytes block)
open NativeTranscript (Transcript FieldPhase)
open NativeFieldVector (State initial execute advance)
open CanonicalTranscriptSampler (executePrefix)
open HayateCollector (prime width)
open HayateFieldRequest (phase address record status tape)
open HayateXofReader (Stream)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

variable (w y : World) (s : Transcript) (a : Input) (n k : ℕ)

theorem trial (u : FieldPhase)
    (eq : ∀ i < u.consumed.length + 8, shake w u.pending.input i = shake y u.pending.input i) :
    executePrefix prime 1 u w = executePrefix prime 1 u y := by
  have hb : bytes w u.pending.input u.consumed.length (CanonicalByteSampler.byteCount prime) =
      bytes y u.pending.input u.consumed.length (CanonicalByteSampler.byteCount prime) := by
    apply congrArg List.ofFn
    funext j
    have length : j.val < 8 := j.isLt
    exact eq (u.consumed.length + j.val) (by omega)
  simp only [executePrefix,NativeTranscript.drawField,hb]
  rfl

theorem same (r : State) (eq : ∀ i < r.phase.consumed.length + k*8,
    shake w r.phase.pending.input i = shake y r.phase.pending.input i) :
    execute prime k r w = execute prime k r y := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    let t := advance prime r (executePrefix prime 1 r.phase w).1
    have len : t.phase.consumed.length = r.phase.consumed.length + 8 := by
      unfold t
      rw [NativeFieldConsumedPrefix.advance_length,width]
    have head : t.phase.pending = r.phase.pending := (NativeFieldVector.advance_header prime r w).1
    have one := trial w y r.phase fun i hi => eq i (by omega)
    have tail := ih t (by
      intro i hi
      rw [head]
      exact eq i (by omega))
    unfold t at tail
    simp only [execute,← one,tail]

def source (b : Stream) : World
  | .inl (_,j) => b j
  | .inr _ => 0

def state (b : Stream) (k : ℕ) :=
  (execute prime k (initial (phase s a n) n) (source b)).1

def finish (b : Stream) : Option State :=
  if h : ∃ k, (state s a n b k).remaining = 0 then some (state s a n b h.choose)
  else none

variable {b : Stream} {r : State}

theorem result : finish s a n b = some r ↔
    ∃ k, state s a n b k = r ∧ r.remaining = 0 := by
  constructor
  · rw [finish]
    split
    next h =>
      intro e
      obtain rfl := Option.some.inj e
      exact ⟨_,rfl,h.choose_spec⟩
    intro e; contradiction
  rintro ⟨l,rfl,done⟩
  have h : ∃ k, (state s a n b k).remaining = 0 := ⟨l,done⟩
  rw [finish,dite_eq_left h]
  exact congrArg some (NativeFieldVector.execute_finished_unique prime h.choose l
    (initial (phase s a n) n) (source b) h.choose_spec done)

theorem finite (h : finish s a n b = some r) :
    ∃ l, ∀ c : Stream, (∀ i < l, c i = b i) → finish s a n c = some r := by
  obtain ⟨f,e,d⟩ := (result _ _ _).mp h
  refine ⟨f*8,?_⟩
  intro c eq
  refine (result _ _ _).mpr ⟨f,?_,d⟩
  have same' := same (source c) (source b) f (initial (phase s a n) n) (by
    intro i hi
    change i < 0 + f*8 at hi
    exact eq i (by omega))
  exact (congrArg Prod.fst same').trans e

theorem sourced :
    state s a n (shake w (address s a n)) k =
    (execute prime k (initial (phase s a n) n) w).1 :=
  congrArg Prod.fst (same _ w k _ (fun _ _ => rfl))

def read := finish s a n (shake w (address s a n))

theorem complete :
    read w s a n = some r ↔
      ∃ k, (record w s a n k).1 = .finished r (NativeTranscript.finishField w r.phase).run.1 := by
  unfold read
  rw [result]
  simp only [sourced]
  constructor
  · rintro ⟨l,e,d⟩
    refine ⟨l,?_⟩
    unfold phase at e
    simp only [record, NativeFieldVector.run_request, NativeFieldVector.driveExecute,
      e,NativeFieldVector.finishExecute,d,ite_true]
  rintro ⟨l,e⟩
  refine ⟨l,?_,?_⟩
  · have h := congrArg NativeFieldVector.stateOf e
    simp only [record,NativeFieldVector.run_request,NativeFieldVector.driveExecute,
      NativeFieldVector.finish_state] at h
    exact h
  have h := NativeFieldVector.request_status prime l s a n w
  unfold record at e
  rw [e] at h
  exact h

theorem success {z : Transcript} (e : status w s a n = .finished r z) : read w s a n = some r := by
  rw [complete]
  have parent := NativeFieldVector.request_finished_parent prime 576 s a n w r z e
  exact ⟨576,by rw [← parent]; exact e⟩

theorem none (e : read w s a n = Option.none) : HayateTape.read n (tape w s a n) = Option.none := by
  rw [HayateFieldRequest.suspended]
  cases h : status w s a n with
  | suspended r => exact ⟨_,rfl⟩
  | finished r z => rw [success _ _ _ _ h] at e; contradiction

theorem on_tape (h : HayateTape.read n (tape w s a n) ≠ Option.none) :
    read w s a n = some (HayateFieldRequest.out w s a n) := by
  unfold HayateFieldRequest.out
  cases e : status w s a n with
  | suspended r => exact False.elim (h ((HayateFieldRequest.suspended _ _ _ _).mpr ⟨_,e⟩))
  | finished r t => exact success _ _ _ _ e

end
end FormalProof4FHE.HasteBoots.HayateStreamField
