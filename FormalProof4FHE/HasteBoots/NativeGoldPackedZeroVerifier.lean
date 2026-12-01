module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket
public import FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate
public import FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction
public import FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality
public import FormalProof4FHE.HasteBoots.NativePrimeRequest
import all Init.Data.String.Defs
@[expose] public section

/-! Online native packed ZeroCheck batch verifier for the atomic schedule.
One step attempts one canonical candidate; rejection retains the same reader
and byte cursor. Completed requests retain their actual receipts, including
zero-length equality requests. Returned subclaims still require the caller's
original factor checks and PCS authentication. Fuel is an analysis prefix,
not a native retry bound. Unchecked internal failures are explicit errors. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier
open NativeGoldPackedZeroWire (Statement Proof Row RoundPacket)
open NativeGoldPackedShape (Shape)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPackedZeroPreflight (Info)
open NativeFieldRepresentation (GoldWord)
open NativeFields (goldilocksModulus)
open NativeTranscript (Transcript Observation)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

structure Subclaim where
  query : List Pair
  expected : List GoldWord
  equality : List GoldWord

inductive Ready where
  | equality | first | round

inductive Purpose where
  | equality (index : Usize) (width tailVars : ℕ)
  | first (width : ℕ)
  | round (width : ℕ) (packet : RoundPacket)

structure Request where
  purpose : Purpose
  before : Transcript
  label : Input
  count : Usize

structure Draw where
  request : Request
  coefficients : NativeFieldVector.State
  after : Transcript

structure CompletedRound where
  packet : RoundPacket
  challenges : List GoldWord
  pair : Pair
  priorExpected : List (List GoldWord)
  expected : List (List GoldWord)
  draw : Draw

inductive Error where
  | reject (reason : NativeGoldPackedZeroPreflight.Error)
  | invalidShape | invalidCount | invalidPacket | invalidCoefficients
  | invalidFirst | invalidInterpolation | invalidEquality | recurrence
  deriving DecidableEq

inductive Control where
  | ready (phase : Ready)
  | sampling (request : Request) (field : NativeFieldVector.State)
  | finished (claims : List Subclaim)
  | failed (error : Error)

structure State where
  transcript : Transcript
  infos : List Info
  equalityIndex : ℕ
  equalities : List (List (List GoldWord))
  mixing : List GoldWord
  firstPair : Option Pair
  round : ℕ
  expected : List (List GoldWord)
  tail : List Pair

structure Machine where
  control : Control
  state : State
  draws : List Draw
  rounds : List CompletedRound

def initial (transcript : Transcript) (statement : Statement) (proof : Proof) : Machine :=
  match NativeGoldPackedZeroPreflight.beginVerify transcript statement proof with
  | .error reason =>
      let before := match reason with
        | .proofShape => NativeGoldPackedZeroWire.bindStatement transcript statement
        | _ => transcript
      ⟨.failed (.reject reason),⟨before,[],0,[],[],none,0,[],[]⟩,[],[]⟩
  | .ok (bound,infos) => ⟨.ready .equality,⟨bound,infos,0,[],[],none,0,[],[]⟩,[],[]⟩

def fail (machine : Machine) (error : Error) : Machine := {machine with control := .failed error}

def equalityLabel : Input := NativeTranscript.utf8 "packed zero atomic equality v4"
def firstLabel : Input := NativeTranscript.utf8 "packed batch zero atomic first coins v4"
def roundLabel : Input := NativeTranscript.utf8 "packed batch zero independent challenges"

def equalityPoints (width tailVars : ℕ) (values : List GoldWord) : List (List GoldWord) :=
  if tailVars = 0 then List.replicate width [] else
    (List.range width).map (fun column => (values.drop (column*tailVars)).take tailVars)

def check (width : ℕ) (messages : List Row) (expected : List (List GoldWord)) : Bool :=
  (messages.zip expected).all (fun pair =>
    if fits : pair.2.length < 2^64 then NativeGoldPackedChecks.checkRound width pair.1 ⟨pair.2,fits⟩ else false)

def claims (statement : Statement) (machine : Machine) (first : Pair) : Option (List Subclaim) :=
  ((statement.val.zip machine.state.equalities).zip machine.state.expected).mapM (fun entry =>
    (NativeGoldPackedPublicEquality.evaluate entry.1.1.width.val entry.1.2 machine.state.mixing machine.state.tail).map
      (fun equality => ⟨first::machine.state.tail,entry.2,equality⟩))

def finish (statement : Statement) (machine : Machine) : Machine :=
  match machine.state.firstPair with
  | none => fail machine .invalidFirst
  | some first => match claims statement machine first with
      | none => fail machine .invalidEquality
      | some output => {machine with control := .finished output}

def prepare (phase : Ready) (statement : Statement) (proof : Proof) (machine : Machine) : Machine ⊕ (Machine × Request) :=
  match phase with
  | .equality =>
      match statement.val[machine.state.equalityIndex]? with
      | none => .inl {machine with control := .ready .first}
      | some shape =>
          if indexFits : machine.state.equalityIndex < 2^64 then
            let count := shape.width.val*(shape.numVariables.val-1)
            if countFits : count < 2^64 then
              let index : Usize := ⟨machine.state.equalityIndex,indexFits⟩
              let before := NativeTranscript.appendBytes machine.state.transcript NativeGoldPackedZeroWire.equalityIndexLabel
                (NativeUsizeMessage.encode index)
              .inr ({machine with state.transcript := before},
                ⟨.equality index shape.width.val (shape.numVariables.val-1),before,equalityLabel,⟨count,countFits⟩⟩)
            else .inl (fail machine .invalidCount)
          else .inl (fail machine .invalidCount)
  | .first =>
      match statement.val.head? with
      | none => .inl (fail machine .invalidShape)
      | some shape =>
          if fits : shape.width.val*shape.width.val < 2^64 ∧ shape.width.val*shape.width.val+shape.width.val < 2^64 then
            let before := NativeGoldPackedZeroWire.bindFirst machine.state.transcript proof
            .inr ({machine with state.transcript := before},
              ⟨.first shape.width.val,before,firstLabel,⟨shape.width.val*shape.width.val+shape.width.val,fits.2⟩⟩)
          else .inl (fail machine .invalidCount)
  | .round =>
      match statement.val.head? with
      | none => .inl (fail machine .invalidShape)
      | some shape =>
          if machine.state.round < shape.numVariables.val-1 then
            if fits : machine.state.round < 2^64 then
              match NativeGoldPackedBatchRoundPacket.packet ⟨machine.state.round,fits⟩ proof with
              | none => .inl (fail machine .invalidPacket)
              | some packet =>
                  if check shape.width.val packet.messages.val machine.state.expected then
                    let before := NativeGoldPackedZeroWire.bindRound machine.state.transcript packet
                    .inr ({machine with state.transcript := before},
                      ⟨.round shape.width.val packet,before,roundLabel,shape.width⟩)
                  else .inl (fail machine .recurrence)
            else .inl (fail machine .invalidCount)
          else .inl (finish statement machine)

def afterField (proof : Proof) (machine : Machine) (request : Request) : NativeFieldVector.Status → Machine
  | .suspended field => {machine with control := .sampling request field}
  | .finished coefficients after =>
      let draw : Draw := ⟨request,coefficients,after⟩
      let received := {machine with state.transcript := after, draws := machine.draws++[draw]}
      let values := coefficients.values.map NativePrimeRequest.goldWord
      if values.length ≠ request.count.val then fail received .invalidCoefficients else
        match request.purpose with
        | .equality index width tailVars =>
            {received with
              control := .ready .equality, state.equalityIndex := index.val+1,
              state.equalities := machine.state.equalities++[equalityPoints width tailVars values]}
        | .first width =>
            let mixing := values.take (width*width)
            let points := values.drop (width*width)
            match NativeGoldPackedChallengePair.challengePair points with
            | none => fail received .invalidFirst
            | some pair =>
                match NativeGoldPackedFirstReduction.initialBatch width proof mixing points with
                | none => fail received .invalidInterpolation
                | some expected =>
                    {received with
                      control := .ready .round, state.mixing := mixing, state.firstPair := some pair,
                      state.round := 0, state.expected := expected, state.tail := []}
        | .round _ packet =>
            match NativeGoldPackedBatchUpdate.update machine.state.expected packet.messages.val values with
            | none => fail received .invalidInterpolation
            | some expected =>
                match NativeGoldPackedChallengePair.challengePair values with
                | none => fail received .invalidInterpolation
                | some pair =>
                    {received with
                      control := .ready .round, state.round := machine.state.round+1,
                      state.expected := expected, state.tail := machine.state.tail++[pair],
                      rounds := machine.rounds++[⟨packet,values,pair,machine.state.expected,expected,draw⟩]}

def tick (statement : Statement) (proof : Proof) (machine : Machine) : Program Machine :=
  match machine.control with
  | .finished _ | .failed _ => .pure machine
  | .ready phase =>
      match prepare phase statement proof machine with
      | .inl stopped => .pure stopped
      | .inr (bound,request) =>
          bind (NativePrimeRequest.beginRequest goldilocksModulus request.before .vector request.label request.count)
            (fun field => .pure {bound with control := .sampling request field})
  | .sampling request field => bind (NativeFieldVector.drive goldilocksModulus 1 field)
      (fun result => .pure (afterField proof machine request result))

def tickExecute (statement : Statement) (proof : Proof) (machine : Machine) (world : World) : Machine × List Observation :=
  match machine.control with
  | .finished _ | .failed _ => (machine,[])
  | .ready phase =>
      match prepare phase statement proof machine with
      | .inl stopped => (stopped,[])
      | .inr (bound,request) =>
          let phase := NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count
          ({bound with control := .sampling request (NativeFieldVector.initial phase request.count.val)},[.start phase.pending.input])
  | .sampling request field =>
      let trial := NativeFieldVector.driveExecute goldilocksModulus 1 field world
      (afterField proof machine request trial.1,trial.2)

theorem run_tick (statement : Statement) (proof : Proof) (machine : Machine) (world : World) :
    (run (tick statement proof machine) world).run = tickExecute statement proof machine world := by
  cases control : machine.control with
  | finished claims => simp only [tick,tickExecute,control,run,CanonicalTranscriptSampler.run_pure]
  | failed error => simp only [tick,tickExecute,control,run,CanonicalTranscriptSampler.run_pure]
  | ready phase =>
      cases prepared : prepare phase statement proof machine with
      | inl stopped => simp only [tick,tickExecute,control,prepared,run,CanonicalTranscriptSampler.run_pure]
      | inr pair =>
          rcases pair with ⟨bound,request⟩
          simp only [tick,tickExecute,control,prepared,OracleProgram.run_bind,ObservationReplay.run_bind,
            NativePrimeRequest.run_beginRequest,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  | sampling request field =>
      simp only [tick,tickExecute,control,OracleProgram.run_bind,ObservationReplay.run_bind,NativeFieldVector.run_drive,
        run,CanonicalTranscriptSampler.run_pure,List.append_nil]

def steps (statement : Statement) (proof : Proof) : ℕ → Machine → Program Machine
  | 0,machine => .pure machine
  | fuel+1,machine => bind (tick statement proof machine) (steps statement proof fuel)

def execute (statement : Statement) (proof : Proof) : ℕ → Machine → World → Machine × List Observation
  | 0,machine,_ => (machine,[])
  | fuel+1,machine,world =>
      let trial := tickExecute statement proof machine world
      let later := execute statement proof fuel trial.1 world
      (later.1,trial.2++later.2)

theorem run_steps (statement : Statement) (proof : Proof) (fuel : ℕ) (machine : Machine) (world : World) :
    (run (steps statement proof fuel machine) world).run = execute statement proof fuel machine world := by
  induction fuel generalizing machine with
  | zero => rfl
  | succ fuel ih => simp only [steps,execute,OracleProgram.run_bind,ObservationReplay.run_bind,run_tick,ih]

theorem execute_add (statement : Statement) (proof : Proof) (first extra : ℕ) (machine : Machine) (world : World) :
    execute statement proof (first+extra) machine world =
      let earlier := execute statement proof first machine world
      let later := execute statement proof extra earlier.1 world
      (later.1,earlier.2++later.2) := by
  induction first generalizing machine with
  | zero => simp only [Nat.zero_add,execute,List.nil_append]
  | succ first ih => simp only [Nat.succ_add,execute,ih,List.append_assoc]

def verifyPrefix (fuel : ℕ) (transcript : Transcript) (statement : Statement) (proof : Proof) : Program Machine :=
  steps statement proof fuel (initial transcript statement proof)

theorem execute_terminal (statement : Statement) (proof : Proof) (fuel : ℕ) (machine : Machine) (world : World)
    (terminal : (∃ claims, machine.control = .finished claims) ∨ ∃ error, machine.control = .failed error) :
    execute statement proof fuel machine world = (machine,[]) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      rcases terminal with ⟨claims,finished⟩ | ⟨error,failed⟩
      · simp only [execute,tickExecute,finished,ih,List.nil_append]
      · simp only [execute,tickExecute,failed,ih,List.nil_append]

theorem sampling_suspended (statement : Statement) (proof : Proof) (machine : Machine) (world : World)
    (request : Request) (field next : NativeFieldVector.State) (control : machine.control = .sampling request field)
    (suspended : (NativeFieldVector.driveExecute goldilocksModulus 1 field world).1 = .suspended next) :
    (tickExecute statement proof machine world).1.control = .sampling request next ∧
      (tickExecute statement proof machine world).1.draws = machine.draws := by
  simp only [tickExecute,control,suspended,afterField,and_self]

/-- A zero-count request completes with its actual receipt, without a
candidate read. The original request header is still the one finalized. -/
theorem sampling_zero (statement : Statement) (proof : Proof) (machine : Machine) (world : World)
    (request : Request) (empty : request.count.val = 0)
    (control : machine.control = .sampling request (NativeFieldVector.initial
      (NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count) request.count.val)) :
    tickExecute statement proof machine world =
      let phase := NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count
      let receipt := (NativeTranscript.finishField world phase).run
      (afterField proof machine request (.finished (NativeFieldVector.initial phase 0) receipt.1),receipt.2) := by
  simp only [tickExecute,control,NativeFieldVector.driveExecute,NativeFieldVector.execute,
    NativeFieldVector.initial,empty,ite_true,NativeFieldVector.finishExecute,List.nil_append]

end FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier
