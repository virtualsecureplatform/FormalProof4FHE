module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier
import all FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.statement' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.statement

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.certificate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.certificate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.initial

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.fail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.fail

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.prepare

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.afterField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.afterField

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.tick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.tick

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.tickExecute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.tickExecute

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.run_tick' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.run_tick

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.steps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.steps

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.execute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.execute

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.run_steps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.run_steps

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.execute_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.execute_add

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.execute_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.execute_terminal

open Lean Elab Command Meta

private partial def constants (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constants arg (constants fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constants body (constants type counts)
  | .letE _ type value body _ => constants body (constants value (constants type counts))
  | .mdata _ body | .proj _ _ body => constants body counts
  | _ => counts

private def body (name : Name) : CommandElabM Expr := do
  match ← getConstInfo name with
  | .defnInfo info => pure info.value
  | .thmInfo info => pure info.value
  | _ => throwError "native packed declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let scope := name.getPrefix
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := [name]
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if (scope.isPrefixOf helper || helper.toString.contains (scope.toString ++ ".")) && !visited.contains helper then
      visited := helper :: visited
      let declaration ← getConstInfo helper
      let value := match declaration with
        | .defnInfo info => some info.value
        | .thmInfo info => some info.value
        | _ => none
      if let some expression := value then
        let added := constants expression
        for (dependency, count) in added.toList do
          counts := counts.insert dependency (counts.getD dependency 0 + count)
          pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"


run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.initial
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.begin,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.bindShape]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.prepare
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.bindFirst,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.beginTail,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.bindRound,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.check]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.afterField
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.afterField]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.tick
    [``FormalProof4FHE.HasteBoots.NativePrimeRequest.beginRequest,
     ``FormalProof4FHE.HasteBoots.NativeFieldVector.drive]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.run_steps
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.run_tick]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.execute_add
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.execute]

namespace NativeGoldSingleCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier
open NativeGoldPackedZeroWire (Instance First Row)
private def shape : NativeGoldPackedShape.Shape := ⟨1,1,1,⟨[(1,⟨[0],by decide⟩)],by decide⟩⟩
private def first : First := ⟨[⟨[0,0],by decide⟩],by decide⟩
private def proof : Instance := ⟨first,⟨[],by decide⟩⟩
private def parent : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def world : InputIndexedOracle.World := fun _ => 0
private def rejected : InputIndexedOracle.World
  | .inl (_,offset) => if offset < 8 then 255 else 0
  | .inr _ => 0
private def machine (fuel : ℕ) (world : InputIndexedOracle.World) := (execute shape proof fuel (initial parent shape proof) world).1
private def finished (machine : Machine) : Bool := match machine.inner.control with | .finished _ => true | _ => false
private def outputs (machine : Machine) : Option (List NativeGoldPackedZeroVerifier.Subclaim) := match machine.inner.control with | .finished claims => some claims | _ => none
example : finished (machine 8 world) = true := by decide +kernel
example : (outputs (machine 8 world)).map (List.map (fun claim => claim.query.length)) = some [1] := by decide +kernel
example : (machine 8 world).inner.draws.map (fun draw => draw.request.count.val) = [0,2] := by decide +kernel
example : (machine 8 world).tailBound = true := by decide +kernel
example : (execute shape proof 8 (initial parent shape proof) world).2.length = 8 := by decide +kernel
example : ((machine 8 world).inner.draws[0]?).map (fun draw => draw.request.before.input) =
    some (NativeGoldSingleZeroWire.bindShape parent shape).input := by rfl
example : ((machine 8 world).inner.draws[1]?).map (fun draw => draw.request.label) =
    some (NativeTranscript.utf8 "packed zero atomic first coins v4") := by rfl
example : NativeGoldSingleZeroWire.beginTail ((machine 8 world).inner.draws[1]'(by decide +kernel)).after shape proof [0] =
    some (machine 8 world).inner.state.transcript := by rfl
example : finished (machine 9 rejected) = true := by decide +kernel
example : finished (machine 8 rejected) = false := by decide +kernel
example : ((machine 9 rejected).inner.draws[1]?).map (fun draw => draw.coefficients.phase.consumed.length) = some 24 := by decide +kernel
private def tailShape := {shape with numVariables := 2}
private def tailProof : Instance := ⟨first,⟨[⟨[0,0,0],by decide⟩],by decide⟩⟩
private def badShapeProof : Instance := ⟨first,⟨[],by decide⟩⟩
private def badRoundProof : Instance := ⟨first,⟨[⟨[1,0,0],by decide⟩],by decide⟩⟩
private def tailMachine (fuel : ℕ) (proof : Instance) := (execute tailShape proof fuel (initial parent tailShape proof) world).1
example : finished (tailMachine 10 tailProof) = true := by decide +kernel
example : (outputs (tailMachine 10 tailProof)).map (List.map (fun claim => claim.query.length)) = some [2] := by decide +kernel
example : (tailMachine 10 tailProof).inner.draws.map (fun draw => draw.request.count.val) = [1,2,1] := by decide +kernel
example : ((tailMachine 10 tailProof).inner.draws[2]?).map (fun draw => draw.request.label) =
    some (NativeTranscript.utf8 "packed independent challenges") := by rfl
example : (tailMachine 10 tailProof).inner.rounds.map (fun entry => entry.packet.round.val) = [0] := by decide +kernel
example : (match (tailMachine 7 badShapeProof).inner.control with | .failed .invalidPacket => true | _ => false) = true := by decide +kernel
example : (tailMachine 7 badShapeProof).inner.draws.length = 2 := by decide +kernel
example : (tailMachine 6 badShapeProof).tailBound = false := by decide +kernel
example : (match (tailMachine 8 badRoundProof).inner.control with | .failed .recurrence => true | _ => false) = true := by decide +kernel
example : (tailMachine 8 badRoundProof).inner.draws.length = 2 := by decide +kernel
example : (tickExecute tailShape badRoundProof (tailMachine 7 badRoundProof) world).2 = [] := by decide +kernel
private def code : NativeGoldBlockCode.Stored := ⟨2,1,2,32,NativeBrakedownContext.modulus,1⟩
private def params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored := ⟨1,1,0,1,code⟩
private def oracle : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored := ⟨params,fun _ => 0⟩
private def opening : NativeGoldPcsOpening.Opening := ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
private def context : NativeGoldRelationVerification.Context :=
  ⟨⟨fun _ => false,fun _ => false,fun _ => none⟩,parent,shape,⟨[oracle],by decide⟩,
    ⟨proof,⟨[⟨[0],by decide⟩],by decide⟩,⟨[opening],by decide⟩⟩,8,0,0⟩
private def choose : NativeGoldPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def reachedRejectedPCS (outcome : NativeGoldRelationVerification.Outcome Unit) : Bool :=
  match outcome with | .verification _ _ _ _ _ (.stopped _ _ _) => true | _ => false
example : reachedRejectedPCS (OracleProgram.run (NativeGoldRelationVerification.program context choose ()) world).run.1 = true := by decide +kernel
example : NativeGoldRelationPreflight.initialCheck shape ⟨[oracle],by decide⟩ ⟨[⟨[0],by decide⟩],by decide⟩ 0 = false := by decide +kernel
end NativeGoldSingleCases
