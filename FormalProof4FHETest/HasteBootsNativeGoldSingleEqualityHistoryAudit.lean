module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory
import Lean
import all Init.Data.String.Defs

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Header' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Header

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Recorded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Recorded

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.RequestOrigin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.RequestOrigin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.ControlOrigin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.ControlOrigin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.PreparedOrigin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.PreparedOrigin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.prepare_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.prepare_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.initial_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.initial_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.tick_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.tick_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.execute_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.execute_valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.initial_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroProgress.initial_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.begin_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.tick_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroProgress.tick_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.prepare_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.after_origin]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.execute_valid
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.tick_valid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.execute_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.initial_valid]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Header,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Recorded,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityDetection.Miss,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized equality endpoint assumes independent polynomial, metadata, draw, point-origin, detection or authentication certificates"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single equality endpoint uses an initialized batch execution endpoint"

namespace NativeGoldEqualityCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier

private theorem history_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : Machine)
    (machineAt : machine = (execute shape proof fuel (initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output) :
    NativeGoldSingleEqualityHistory.Recorded parent shape machine.inner := by
  subst machine
  exact NativeGoldSingleEqualityHistory.initialized parent shape proof fuel world output finished
private def shape : NativeGoldPackedShape.Shape := ⟨3,2,1,⟨[(1,⟨[0],by decide⟩)],by decide⟩⟩
private def row : NativeGoldPackedZeroWire.Row := ⟨[0,0,0,0],by decide⟩
private def proof : NativeGoldPackedZeroWire.Instance :=
  ⟨⟨[row,row],by decide⟩,⟨[⟨[0,0,0,0,0,0,0],by decide⟩,⟨[0,0,0,0,0,0,0],by decide⟩],by decide⟩⟩
private def parent : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def stream (offset : ℕ) : Fin 256 := ⟨(((offset/8)%6+1)/256^(offset%8))%256,Nat.mod_lt _ (by decide)⟩
private def world : InputIndexedOracle.World
  | .inl (_,offset) => stream offset
  | .inr _ => 0
private def rejected : InputIndexedOracle.World
  | .inl (_,offset) => if offset < 8 then 255 else stream (offset-8)
  | .inr _ => 0
private def machine := (execute shape proof 21 (initial parent shape proof) world).1
private def claimsOf (control : NativeGoldPackedZeroVerifier.Control) : List NativeGoldPackedZeroVerifier.Subclaim :=
  match control with | .finished claims => claims | _ => []
private theorem finished_of_flag (control : NativeGoldPackedZeroVerifier.Control)
    (reached : (match control with | .finished _ => true | _ => false) = true) :
    control = .finished (claimsOf control) := by
  cases control with
  | finished claims => rfl
  | ready phase => cases reached
  | sampling request field => cases reached
  | failed reason => cases reached
private def output := claimsOf machine.inner.control
private theorem finished : machine.inner.control = .finished output :=
  finished_of_flag machine.inner.control (by decide +kernel)
private def draw : NativeGoldPackedZeroVerifier.Draw := machine.inner.draws[0]'(by decide +kernel)
private def points : List (List NativeFieldRepresentation.GoldWord) := machine.inner.state.equalities[0]'(by decide +kernel)
example : draw.coefficients.values = [1,2,3,4] := by decide +kernel
example : points = [[1,2],[3,4]] := by decide +kernel
example : machine.inner.draws.map (fun draw => draw.request.count.val) = [4,6,2,2] := by decide +kernel
example : draw.request.before.input = (NativeGoldSingleZeroWire.bindShape parent shape).input := by decide +kernel
example : draw.request.label = NativeGoldPackedZeroVerifier.equalityLabel := by decide +kernel
private def rejectedMachine := (execute shape proof 25 (initial parent shape proof) rejected).1
private def rejectedDraw : NativeGoldPackedZeroVerifier.Draw := rejectedMachine.inner.draws[0]'(by decide +kernel)
example : (match rejectedMachine.inner.control with | .finished _ => true | _ => false) = true := by decide +kernel
example : rejectedDraw.coefficients.values = [1,2,3,4] := by decide +kernel
example : rejectedDraw.coefficients.phase.consumed.length = 40 := by decide +kernel
example : (execute shape proof 2 (initial parent shape proof) rejected).1.inner.state.equalities = [] := by decide +kernel
example : NativeGoldSingleEqualityHistory.Recorded parent shape machine.inner :=
  history_from_machine parent shape proof 21 world machine rfl output finished
private def zeroShape := {shape with numVariables := 1}
private def zeroProof : NativeGoldPackedZeroWire.Instance := {proof with rest := ⟨[],by decide⟩}
private def zeroMachine := (execute zeroShape zeroProof 12 (initial parent zeroShape zeroProof) world).1
example : (match zeroMachine.inner.control with | .finished _ => true | _ => false) = true := by decide +kernel
example : zeroMachine.inner.state.equalities = [[[],[]]] := by decide +kernel
example : zeroMachine.inner.draws.map (fun draw => draw.request.count.val) = [0,6] := by decide +kernel
end NativeGoldEqualityCases
