module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
@[expose] public section

/-! The actual single equality request is retained through the complete
execution. Its seed is the original single shape binding, without a batch
index frame. The stored rows are exactly its completed raw draw's chunks. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory
open NativeGoldSingleZeroVerifier
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Ready Request Draw Subclaim)
open NativeGoldPackedZeroDimensions (Geometry)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

def Header (parent : Transcript) (shape : Shape) (request : Request) : Prop :=
  request.purpose = .equality 0 shape.width.val (shape.numVariables.val-1) ∧
    request.before = NativeGoldSingleZeroWire.bindShape parent shape ∧
    request.label = NativeGoldPackedZeroVerifier.equalityLabel ∧
    request.count.val = shape.width.val*(shape.numVariables.val-1)

def Recorded (parent : Transcript) (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine) : Prop :=
  ∃ draw, draw ∈ machine.draws ∧ Header parent shape draw.request ∧
    machine.state.equalityIndex = 1 ∧ machine.state.equalities =
      [NativeGoldPackedZeroVerifier.equalityPoints shape.width.val (shape.numVariables.val-1)
        (draw.coefficients.values.map NativePrimeRequest.goldWord)]

def Origin (parent : Transcript) (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine) : Prop :=
  (machine.state.equalityIndex = 0 ∧ machine.state.equalities = [] ∧
    machine.state.transcript = NativeGoldSingleZeroWire.bindShape parent shape) ∨ Recorded parent shape machine

def RequestOrigin (parent : Transcript) (shape : Shape) (request : Request) : Prop :=
  match request.purpose with | .equality _ _ _ => Header parent shape request | _ => True

def ControlOrigin (parent : Transcript) (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine) : Prop :=
  match machine.control with
  | .failed _ => True
  | .sampling request _ => Origin parent shape machine ∧ RequestOrigin parent shape request
  | _ => Origin parent shape machine

def Valid {shape : Shape} {proof : Instance} (geometry : Geometry (statement shape) (certificate proof))
    (parent : Transcript) (machine : Machine) : Prop :=
  NativeGoldPackedZeroProgress.Valid geometry machine.inner ∧ ControlOrigin parent shape machine.inner

private theorem recorded_of_done (parent : Transcript) (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine)
    (origin : Origin parent shape machine) (done : machine.state.equalityIndex = 1) : Recorded parent shape machine := by
  rcases origin with ⟨zero,_,_⟩ | recorded
  · omega
  · exact recorded

private theorem recorded_append (parent : Transcript) (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine)
    (recorded : Recorded parent shape machine) (transcript : Transcript) (draw : Draw) :
    Recorded parent shape {machine with state.transcript := transcript,draws := machine.draws++[draw]} := by
  obtain ⟨original,member,header,index,points⟩ := recorded
  exact ⟨original,List.mem_append_left _ member,header,index,points⟩

private theorem finish_origin (parent : Transcript) (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine)
    (recorded : Recorded parent shape machine) :
    ControlOrigin parent shape (NativeGoldPackedZeroVerifier.finish (statement shape) machine) := by
  unfold NativeGoldPackedZeroVerifier.finish
  split
  · trivial
  · split
    · trivial
    · exact Or.inr recorded

def PreparedOrigin (parent : Transcript) (shape : Shape) : Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => ControlOrigin parent shape stopped.inner
  | .inr (bound,request) => Origin parent shape bound.inner ∧ RequestOrigin parent shape request

theorem prepare_origin (parent : Transcript) (shape : Shape) (proof : Instance)
    (geometry : Geometry (statement shape) (certificate proof)) (phase : Ready) (machine : Machine)
    (active : NativeGoldPackedZeroProgress.ReadyValid geometry phase machine.inner)
    (origin : Origin parent shape machine.inner) : PreparedOrigin parent shape (prepare phase shape proof machine) := by
  cases phase with
  | equality =>
      simp only [prepare]
      split
      · rename_i zero
        have empty : machine.inner.state.transcript = NativeGoldSingleZeroWire.bindShape parent shape := by
          rcases origin with empty | ⟨_,_,_,done,_⟩
          · exact empty.2.2
          · omega
        split
        · exact ⟨origin,rfl,empty,rfl,rfl⟩
        · trivial
      · exact origin
  | first =>
      have done : machine.inner.state.equalityIndex = 1 := active.2
      have recorded := recorded_of_done parent shape machine.inner origin done
      simp only [prepare]
      split
      · exact ⟨Or.inr recorded,trivial⟩
      · trivial
  | round =>
      have done : machine.inner.state.equalityIndex = 1 := active.done
      have recorded := recorded_of_done parent shape machine.inner origin done
      simp only [prepare]
      split
      · split
        · trivial
        · split
          · trivial
          · exact Or.inr recorded
      · split
        · split
          · split
            · trivial
            · split
              · trivial
              · split
                · exact ⟨Or.inr recorded,trivial⟩
                · trivial
          · trivial
        · exact finish_origin parent shape machine.inner recorded

theorem after_origin (parent : Transcript) (shape : Shape) (proof : Instance)
    (geometry : Geometry (statement shape) (certificate proof)) (machine : Machine) (request : Request)
    (active : NativeGoldPackedZeroProgress.RequestValid geometry request machine.inner)
    (origin : Origin parent shape machine.inner) (requestOrigin : RequestOrigin parent shape request)
    (status : NativeFieldVector.Status) : ControlOrigin parent shape (afterField proof machine request status).inner := by
  cases status with
  | suspended field => exact ⟨origin,requestOrigin⟩
  | finished coefficients transcript =>
      simp only [afterField,NativeGoldPackedZeroVerifier.afterField]
      split
      · trivial
      · cases purpose : request.purpose with
        | equality index width tailVars =>
            simp only [NativeGoldPackedZeroProgress.RequestValid,purpose] at active
            have header : Header parent shape request := by simpa only [RequestOrigin,purpose] using requestOrigin
            have equal := purpose.symm.trans header.1
            cases equal
            have indexZero : machine.inner.state.equalityIndex = 0 := by
              have matched : (0 : NativeUsizeMessage.Usize).val = machine.inner.state.equalityIndex := active.2.1
              exact matched.symm
            have empty : machine.inner.state.equalities = [] := by
              rcases origin with empty | ⟨_,_,_,done,_⟩
              · exact empty.2.1
              · omega
            simp only
            refine Or.inr ⟨⟨request,coefficients,transcript⟩,List.mem_append_right _ List.mem_cons_self,header,rfl,?_⟩
            rw [empty,List.nil_append]
        | first width =>
            simp only [NativeGoldPackedZeroProgress.RequestValid,purpose] at active
            have done : machine.inner.state.equalityIndex = 1 := active.2.1
            have recorded := recorded_append parent shape machine.inner (recorded_of_done parent shape machine.inner origin done)
              transcript ⟨request,coefficients,transcript⟩
            simp only
            split
            · trivial
            · split
              · trivial
              · exact Or.inr recorded
        | round width packet =>
            simp only [NativeGoldPackedZeroProgress.RequestValid,purpose] at active
            have done : machine.inner.state.equalityIndex = 1 := by
              have data : NativeGoldPackedZeroProgress.After geometry machine.inner := active.1
              exact data.done
            have recorded := recorded_append parent shape machine.inner (recorded_of_done parent shape machine.inner origin done)
              transcript ⟨request,coefficients,transcript⟩
            simp only
            split
            · trivial
            · split
              · trivial
              · exact Or.inr recorded

theorem initial_valid (parent bound : Transcript) (shape : Shape) (proof : Instance) (info : NativeGoldPackedZeroPreflight.Info)
    (begun : NativeGoldSingleZeroWire.begin parent shape proof = .ok (bound,info))
    (geometry : Geometry (statement shape) (certificate proof)) : Valid geometry parent (initial parent shape proof) := by
  refine ⟨NativeGoldSingleZeroProgress.initial_valid parent bound shape proof info begun geometry,?_⟩
  have binding := (NativeGoldSingleZeroWire.begin_spec parent bound shape proof info begun).2.2
  simp only [initial,begun,ControlOrigin]
  exact Or.inl ⟨rfl,rfl,binding⟩

theorem tick_valid (parent : Transcript) (shape : Shape) (proof : Instance)
    (geometry : Geometry (statement shape) (certificate proof)) (machine : Machine) (world : World)
    (previous : Valid geometry parent machine) : Valid geometry parent (tickExecute shape proof machine world).1 := by
  refine ⟨NativeGoldSingleZeroProgress.tick_valid shape proof geometry machine world previous.1,?_⟩
  cases control : machine.inner.control with
  | failed reason => simp only [tickExecute,control,ControlOrigin]
  | finished claims => simpa only [tickExecute,control] using previous.2
  | ready phase =>
      have active : NativeGoldPackedZeroProgress.ReadyValid geometry phase machine.inner := by
        simpa only [NativeGoldPackedZeroProgress.Valid,control] using previous.1
      have origin : Origin parent shape machine.inner := by simpa only [ControlOrigin,control] using previous.2
      have prepared := prepare_origin parent shape proof geometry phase machine active origin
      cases result : prepare phase shape proof machine with
      | inl stopped =>
          rw [result] at prepared
          simpa only [tickExecute,control,result,PreparedOrigin] using prepared
      | inr pair =>
          rcases pair with ⟨bound,request⟩
          rw [result] at prepared
          simpa only [tickExecute,control,result,ControlOrigin,PreparedOrigin,Origin,Recorded] using prepared
  | sampling request field =>
      have active : NativeGoldPackedZeroProgress.RequestValid geometry request machine.inner := by
        simpa only [NativeGoldPackedZeroProgress.Valid,control] using previous.1
      have origin : Origin parent shape machine.inner ∧ RequestOrigin parent shape request := by
        simpa only [ControlOrigin,control] using previous.2
      simp only [tickExecute,control]
      exact after_origin parent shape proof geometry machine request active origin.1 origin.2 _

theorem execute_valid (parent : Transcript) (shape : Shape) (proof : Instance)
    (geometry : Geometry (statement shape) (certificate proof)) (fuel : ℕ) (machine : Machine) (world : World)
    (previous : Valid geometry parent machine) : Valid geometry parent (execute shape proof fuel machine world).1 := by
  induction fuel generalizing machine with
  | zero => exact previous
  | succ fuel ih => exact ih _ (tick_valid parent shape proof geometry machine world previous)

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    Recorded parent shape (execute shape proof fuel (initial parent shape proof) world).1.inner := by
  obtain ⟨bound,info,begun,geometry,_,contract,_⟩ := NativeGoldSingleZeroReturned.returned parent shape proof fuel world output finished
  have valid := execute_valid parent shape proof geometry fuel _ world (initial_valid parent bound shape proof info begun geometry)
  have origin : Origin parent shape (execute shape proof fuel (initial parent shape proof) world).1.inner := by
    simpa only [ControlOrigin,finished] using valid.2
  exact recorded_of_done parent shape _ origin contract.progress.done

end FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory
