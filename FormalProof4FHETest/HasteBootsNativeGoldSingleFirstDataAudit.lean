module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.Facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.Facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant.completed_draw,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch_related,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.initial_dimensions]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.SourceIdentity,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.Recovery,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized first endpoint assumes independent polynomial, metadata, draw, mixing, source or authentication certificates"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single first endpoint uses an initialized batch execution endpoint"

namespace NativeGoldFirstCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier
open NativeFieldRepresentation (goldValue)

private theorem raw_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : Machine)
    (machineAt : machine = (execute shape proof fuel (initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output) :
    ∃ bound info, NativeGoldSingleZeroWire.begin parent shape proof = .ok (bound,info) ∧
      ∃ draw first claim points, NativeGoldSingleFirstData.Facts world shape proof machine.inner draw first claim points := by
  subst machine
  exact NativeGoldSingleFirstData.initialized parent shape proof fuel world output finished
private def shape : NativeGoldPackedShape.Shape := ⟨1,2,1,⟨[(1,⟨[0,0],by decide⟩)],by decide⟩⟩
private def row : NativeGoldPackedZeroWire.Row := ⟨[0,0,0,0,24,120,360],by decide⟩
private def proof : NativeGoldPackedZeroWire.Instance := ⟨⟨[row,row],by decide⟩,⟨[],by decide⟩⟩
private def parent : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def values : List ℕ := [1,NativeFields.goldilocksModulus-1,2,NativeFields.goldilocksModulus-2,4,5]
private def world : InputIndexedOracle.World
  | .inl (_,offset) => ⟨((values[offset/8]?.getD 0)/256^(offset%8))%256,Nat.mod_lt _ (by decide)⟩
  | .inr _ => 0
private def machine := (execute shape proof 12 (initial parent shape proof) world).1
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
private theorem singleton_get {A : Type} (items : List A) (count : items.length = 1) :
    ∃ inside : 0 < items.length, items = [items[0]'inside] := by
  obtain ⟨value,same⟩ := List.length_eq_one_iff.mp count
  subst items
  exact ⟨Nat.zero_lt_succ 0,rfl⟩
private def returnedClaim : NativeGoldPackedZeroVerifier.Subclaim := output[0]'(by decide +kernel)
private theorem single_finished : machine.inner.control = .finished [returnedClaim] := by
  obtain ⟨inside,same⟩ := singleton_get output (by decide +kernel)
  exact finished.trans (congrArg NativeGoldPackedZeroVerifier.Control.finished same)
private def draw : NativeGoldPackedZeroVerifier.Draw := machine.inner.draws[1]'(by decide +kernel)
example : draw.coefficients.values = values := by decide +kernel
example : machine.inner.state.mixing.map goldValue = [1,-1,2,-2] := by decide +kernel
example : ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop 4).map Fin.val = [4,5] := by decide +kernel
example : machine.inner.state.expected.map (List.map goldValue) = [[0,0]] := by decide +kernel
example : machine.inner.state.equalities = [[[],[]]] := by decide +kernel
example : machine.inner.state.tail = [] := by decide +kernel
example : draw.request.count.val = 6 := by decide +kernel
example : machine.inner.draws.map (fun draw => draw.request.count.val) = [0,6] := by decide +kernel
example : ∃ bound info, NativeGoldSingleZeroWire.begin parent shape proof = .ok (bound,info) ∧
    ∃ draw first claim points, NativeGoldSingleFirstData.Facts world shape proof machine.inner draw first claim points :=
  raw_from_machine parent shape proof 12 world machine rfl output finished
private def badRow : NativeGoldPackedZeroWire.Row := ⟨[0,0,0,1,24,120,360],by decide⟩
private def badProof : NativeGoldPackedZeroWire.Instance := {proof with first := ⟨[badRow,row],by decide⟩}
example : NativeGoldPackedChecks.checkFirst shape badProof.first = false := by decide +kernel
example : (execute shape badProof 12 (initial parent shape badProof) world).1.inner.draws.length = 0 := by decide +kernel
end NativeGoldFirstCases
