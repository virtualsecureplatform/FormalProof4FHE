module
public import FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
@[expose] public section

/-! Every active or completed field draw of the actual single ZeroCheck is
an execution of its original canonical collector. Retained raw observations
include rejected candidates and receipt finalization. Initialized endpoints
derive these origins rather than accepting sampled-word certificates. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs
open NativeGoldSingleZeroVerifier (Machine initial prepare tickExecute execute afterField statement certificate)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Ready Request Draw)
open NativeGoldPackedZeroFieldInvariant (fieldPhase)
open NativeTranscript (Transcript Observation)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World)
noncomputable section

def All (world : World) (machine : Machine) (history : List Observation) : Prop :=
  ∀ draw ∈ machine.inner.draws,
    NativeFieldCollectorLogs.Source goldilocksModulus (fieldPhase draw.request) draw.request.count.val draw.coefficients world history ∧
      draw.coefficients.remaining = 0

def Traced (world : World) (machine : Machine) (history : List Observation) : Prop :=
  All world machine history ∧ ∀ request field, machine.inner.control = .sampling request field →
    NativeFieldCollectorLogs.Source goldilocksModulus (fieldPhase request) request.count.val field world history

theorem all_mono {world : World} {machine : Machine} {before after : List Observation}
    (traced : All world machine before) (included : before.Sublist after) : All world machine after := by
  intro draw member
  exact ⟨NativeFieldCollectorLogs.mono (traced draw member).1 included,(traced draw member).2⟩

private def Prepared (world : World) (history : List Observation) : Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => Traced world stopped history
  | .inr (bound,_) => All world bound history

private theorem prepare_traced (world : World) (phase : Ready) (shape : Shape) (proof : Instance) (machine : Machine)
    (history : List Observation) (traced : All world machine history) : Prepared world history (prepare phase shape proof machine) := by
  cases phase with
  | equality =>
      simp only [prepare]
      split
      · split
        · exact traced
        · exact ⟨traced,by intro request field impossible; cases impossible⟩
      · exact ⟨traced,by intro request field impossible; cases impossible⟩
  | first =>
      simp only [prepare]
      split
      · exact traced
      · exact ⟨traced,by intro request field impossible; cases impossible⟩
  | round =>
      simp only [prepare]
      split
      · split
        · exact ⟨traced,by intro request field impossible; cases impossible⟩
        · split <;> exact ⟨traced,by intro request field impossible; cases impossible⟩
      · split
        · split
          · split
            · exact ⟨traced,by intro request field impossible; cases impossible⟩
            · split
              · exact ⟨traced,by intro request field impossible; cases impossible⟩
              · split
                · exact traced
                · exact ⟨traced,by intro request field impossible; cases impossible⟩
          · exact ⟨traced,by intro request field impossible; cases impossible⟩
        · unfold NativeGoldPackedZeroVerifier.finish
          split
          · exact ⟨traced,by intro request field impossible; cases impossible⟩
          · split <;> exact ⟨traced,by intro request field impossible; cases impossible⟩

private theorem finished (world : World) (proof : Instance) (machine : Machine) (request : Request)
    (field : NativeFieldVector.State) (after : Transcript) (history : List Observation)
    (previous : All world machine history)
    (source : NativeFieldCollectorLogs.Source goldilocksModulus (fieldPhase request) request.count.val field world history)
    (complete : field.remaining = 0) : Traced world (afterField proof machine request (.finished field after)) history := by
  have same := NativeGoldPackedZeroFieldInvariant.after_finished (certificate proof) machine.inner request field after
  refine ⟨?_,?_⟩
  · intro draw member
    change draw ∈ (NativeGoldPackedZeroVerifier.afterField (certificate proof) machine.inner request (.finished field after)).draws at member
    rw [same.1] at member
    rcases List.mem_append.mp member with old | added
    · exact previous draw old
    · cases List.mem_singleton.mp added
      exact ⟨source,complete⟩
  · intro other values impossible
    change (NativeGoldPackedZeroVerifier.afterField (certificate proof) machine.inner request (.finished field after)).control =
      .sampling other values at impossible
    have stopped := same.2
    rw [impossible] at stopped
    exact False.elim stopped.1

theorem tick (world : World) (shape : Shape) (proof : Instance) (machine : Machine) (history : List Observation)
    (traced : Traced world machine history) :
    Traced world (tickExecute shape proof machine world).1 (history++(tickExecute shape proof machine world).2) := by
  cases control : machine.inner.control with
  | finished claims => simpa only [tickExecute,control,List.append_nil] using traced
  | failed reason => simpa only [tickExecute,control,List.append_nil] using traced
  | ready phase =>
      have prepared := prepare_traced world phase shape proof machine history traced.1
      cases result : prepare phase shape proof machine with
      | inl stopped =>
          rw [result] at prepared
          simpa only [tickExecute,control,result,List.append_nil,Prepared] using prepared
      | inr pair =>
          rcases pair with ⟨bound,request⟩
          rw [result] at prepared
          simp only [tickExecute,control,result,Traced]
          refine ⟨all_mono prepared (List.sublist_append_left _ _),?_⟩
          intro other field same
          obtain ⟨rfl,rfl⟩ := NativeGoldPackedZeroVerifier.Control.sampling.inj same
          exact NativeFieldCollectorLogs.initial goldilocksModulus (fieldPhase request) request.count.val world _
  | sampling request field =>
      have collected := NativeFieldCollectorLogs.drive goldilocksModulus 1 request.count.val (fieldPhase request) field world history
        (traced.2 request field control)
      have complete := NativeFieldVector.finish_status world (NativeFieldVector.execute goldilocksModulus 1 field world).1
      change NativeFieldVector.StatusValid (NativeFieldVector.driveExecute goldilocksModulus 1 field world).1 at complete
      cases result : (NativeFieldVector.driveExecute goldilocksModulus 1 field world).1 with
      | suspended next =>
          rw [result] at collected
          simp only [tickExecute,control,result,afterField,NativeGoldPackedZeroVerifier.afterField,Traced]
          refine ⟨all_mono traced.1 (List.sublist_append_left _ _),?_⟩
          intro other values same
          obtain ⟨rfl,rfl⟩ := NativeGoldPackedZeroVerifier.Control.sampling.inj same
          exact collected
      | finished coefficients after =>
          rw [result] at collected complete
          simpa only [tickExecute,control,result] using
            finished world proof machine request coefficients after _
              (all_mono traced.1 (List.sublist_append_left _ _)) collected complete

theorem steps (world : World) (shape : Shape) (proof : Instance) (fuel : ℕ) (machine : Machine) (history : List Observation)
    (traced : Traced world machine history) :
    Traced world (execute shape proof fuel machine world).1 (history++(execute shape proof fuel machine world).2) := by
  induction fuel generalizing machine history with
  | zero => simpa only [execute,List.append_nil] using traced
  | succ fuel ih =>
      simpa only [execute,List.append_assoc] using ih _ _ (tick world shape proof machine history traced)

theorem initialized (world : World) (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) :
    Traced world (execute shape proof fuel (initial parent shape proof) world).1
      (execute shape proof fuel (initial parent shape proof) world).2 := by
  have traced : Traced world (initial parent shape proof) [] := by
    unfold initial
    split <;> exact ⟨(by intro draw member; cases member),(by intro request field impossible; cases impossible)⟩
  simpa only [List.nil_append] using steps world shape proof fuel _ [] traced

theorem draw (world : World) (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (draw : Draw)
    (member : draw ∈ (execute shape proof fuel (initial parent shape proof) world).1.inner.draws) :
    NativeFieldCollectorLogs.Source goldilocksModulus (fieldPhase draw.request) draw.request.count.val draw.coefficients world
      (execute shape proof fuel (initial parent shape proof) world).2 ∧ draw.coefficients.remaining = 0 :=
  (initialized world parent shape proof fuel).1 draw member

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleFieldLogs
