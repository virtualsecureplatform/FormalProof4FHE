module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier
@[expose] public section

/-! Atomic single packed ZeroCheck used by canonical PBS v12/schedule five.
The shared arithmetic state is reused, but every framing, guard position
and request below is the single native path: no batch shape/first/round or
equality-index frame is emitted. Tail validation/binding follows the first
completed reduction. Fuel is a resumable analysis prefix, not a retry cap. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance Statement Proof)
open NativeGoldPackedZeroVerifier (Ready Request)
open NativeTranscript (Transcript Observation)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)

abbrev statement (shape : Shape) : Statement := ⟨[shape],by change 1 < 2^64; decide⟩
abbrev certificate (proof : Instance) : Proof := ⟨[proof],by change 1 < 2^64; decide⟩

structure Machine where
  inner : NativeGoldPackedZeroVerifier.Machine
  tailBound : Bool

def initial (parent : Transcript) (shape : Shape) (proof : Instance) : Machine :=
  match NativeGoldSingleZeroWire.begin parent shape proof with
  | .error reason =>
      let before := match reason with | .metadata => parent | .first => NativeGoldSingleZeroWire.bindShape parent shape
      ⟨⟨.failed .invalidFirst,⟨before,[],0,[],[],none,0,[],[]⟩,[],[]⟩,false⟩
  | .ok (bound,info) => ⟨⟨.ready .equality,⟨bound,[info],0,[],[],none,0,[],[]⟩,[],[]⟩,false⟩

def fail (machine : Machine) (reason : NativeGoldPackedZeroVerifier.Error) : Machine :=
  {machine with inner := NativeGoldPackedZeroVerifier.fail machine.inner reason}

def prepare (phase : Ready) (shape : Shape) (proof : Instance) (machine : Machine) : Machine ⊕ (Machine × Request) :=
  match phase with
  | .equality =>
      if machine.inner.state.equalityIndex = 0 then
        let count := shape.width.val*(shape.numVariables.val-1)
        if fits : count < 2^64 then .inr (machine,⟨.equality 0 shape.width.val (shape.numVariables.val-1),
          machine.inner.state.transcript,NativeGoldPackedZeroVerifier.equalityLabel,⟨count,fits⟩⟩)
        else .inl (fail machine .invalidCount)
      else .inl {machine with inner.control := .ready .first}
  | .first =>
      if fits : shape.width.val*shape.width.val < 2^64 ∧ shape.width.val*shape.width.val+shape.width.val < 2^64 then
        let before := NativeGoldSingleZeroWire.bindFirst machine.inner.state.transcript proof.first
        .inr ({machine with inner.state.transcript := before},⟨.first shape.width.val,before,
          NativeTranscript.utf8 "packed zero atomic first coins v4",⟨shape.width.val*shape.width.val+shape.width.val,fits.2⟩⟩)
      else .inl (fail machine .invalidCount)
  | .round =>
      if !machine.tailBound then
        match machine.inner.state.expected.head? with
        | none => .inl (fail machine .invalidFirst)
        | some expected => match NativeGoldSingleZeroWire.beginTail machine.inner.state.transcript shape proof expected with
            | none => .inl (fail machine .invalidPacket)
            | some before => .inl {machine with tailBound := true,inner.state.transcript := before,inner.control := .ready .round}
      else if machine.inner.state.round < shape.numVariables.val-1 then
        if fits : machine.inner.state.round < 2^64 then
          match NativeGoldPackedBatchRoundPacket.packet ⟨machine.inner.state.round,fits⟩ (certificate proof) with
          | none => .inl (fail machine .invalidPacket)
          | some packet => match packet.messages.val.head? with
              | none => .inl (fail machine .invalidPacket)
              | some message => if NativeGoldPackedZeroVerifier.check shape.width.val packet.messages.val machine.inner.state.expected then
                  let before := NativeGoldSingleZeroWire.bindRound machine.inner.state.transcript message
                  .inr ({machine with inner.state.transcript := before},⟨.round shape.width.val packet,before,
                    NativeTranscript.utf8 "packed independent challenges",shape.width⟩)
                else .inl (fail machine .recurrence)
        else .inl (fail machine .invalidCount)
      else .inl {machine with inner := NativeGoldPackedZeroVerifier.finish (statement shape) machine.inner}

def afterField (proof : Instance) (machine : Machine) (request : Request) (status : NativeFieldVector.Status) : Machine :=
  {machine with inner := NativeGoldPackedZeroVerifier.afterField (certificate proof) machine.inner request status}

def tick (shape : Shape) (proof : Instance) (machine : Machine) : Program Machine :=
  match machine.inner.control with
  | .finished _ | .failed _ => .pure machine
  | .ready phase => match prepare phase shape proof machine with
      | .inl stopped => .pure stopped
      | .inr (bound,request) => bind (NativePrimeRequest.beginRequest goldilocksModulus request.before .vector request.label request.count)
          (fun field => .pure {bound with inner.control := .sampling request field})
  | .sampling request field => bind (NativeFieldVector.drive goldilocksModulus 1 field)
      (fun result => .pure (afterField proof machine request result))

def tickExecute (shape : Shape) (proof : Instance) (machine : Machine) (world : World) : Machine × List Observation :=
  match machine.inner.control with
  | .finished _ | .failed _ => (machine,[])
  | .ready phase => match prepare phase shape proof machine with
      | .inl stopped => (stopped,[])
      | .inr (bound,request) =>
          let fieldPhase := NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count
          ({bound with inner.control := .sampling request (NativeFieldVector.initial fieldPhase request.count.val)},[.start fieldPhase.pending.input])
  | .sampling request field =>
      let trial := NativeFieldVector.driveExecute goldilocksModulus 1 field world
      (afterField proof machine request trial.1,trial.2)

theorem run_tick (shape : Shape) (proof : Instance) (machine : Machine) (world : World) :
    (run (tick shape proof machine) world).run = tickExecute shape proof machine world := by
  cases control : machine.inner.control with
  | finished claims => simp only [tick,tickExecute,control,run,CanonicalTranscriptSampler.run_pure]
  | failed error => simp only [tick,tickExecute,control,run,CanonicalTranscriptSampler.run_pure]
  | ready phase =>
      cases prepared : prepare phase shape proof machine with
      | inl stopped => simp only [tick,tickExecute,control,prepared,run,CanonicalTranscriptSampler.run_pure]
      | inr pair =>
          rcases pair with ⟨bound,request⟩
          simp only [tick,tickExecute,control,prepared,OracleProgram.run_bind,ObservationReplay.run_bind,
            NativePrimeRequest.run_beginRequest,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  | sampling request field =>
      simp only [tick,tickExecute,control,OracleProgram.run_bind,ObservationReplay.run_bind,NativeFieldVector.run_drive,
        run,CanonicalTranscriptSampler.run_pure,List.append_nil]

def steps (shape : Shape) (proof : Instance) : ℕ → Machine → Program Machine
  | 0,machine => .pure machine
  | fuel+1,machine => bind (tick shape proof machine) (steps shape proof fuel)

def execute (shape : Shape) (proof : Instance) : ℕ → Machine → World → Machine × List Observation
  | 0,machine,_ => (machine,[])
  | fuel+1,machine,world =>
      let trial := tickExecute shape proof machine world
      let later := execute shape proof fuel trial.1 world
      (later.1,trial.2++later.2)

theorem run_steps (shape : Shape) (proof : Instance) (fuel : ℕ) (machine : Machine) (world : World) :
    (run (steps shape proof fuel machine) world).run = execute shape proof fuel machine world := by
  induction fuel generalizing machine with
  | zero => rfl
  | succ fuel ih => simp only [steps,execute,OracleProgram.run_bind,ObservationReplay.run_bind,run_tick,ih]

theorem execute_add (shape : Shape) (proof : Instance) (first extra : ℕ) (machine : Machine) (world : World) :
    execute shape proof (first+extra) machine world =
      let earlier := execute shape proof first machine world
      let later := execute shape proof extra earlier.1 world
      (later.1,earlier.2++later.2) := by
  induction first generalizing machine with
  | zero => simp only [Nat.zero_add,execute,List.nil_append]
  | succ first ih => simp only [Nat.succ_add,execute,ih,List.append_assoc]

theorem execute_terminal (shape : Shape) (proof : Instance) (fuel : ℕ) (machine : Machine) (world : World)
    (terminal : (∃ claims, machine.inner.control = .finished claims) ∨ ∃ error, machine.inner.control = .failed error) :
    execute shape proof fuel machine world = (machine,[]) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      rcases terminal with ⟨claims,finished⟩ | ⟨error,failed⟩
      · simp only [execute,tickExecute,finished,ih,List.nil_append]
      · simp only [execute,tickExecute,failed,ih,List.nil_append]

end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier
