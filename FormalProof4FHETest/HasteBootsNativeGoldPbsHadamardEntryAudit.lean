module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.Proof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.Proof

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.Execution' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.Execution

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.input' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.input

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.runtime' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.runtime

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.afterBinding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.afterBinding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.afterBinding
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicKey,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationVerification.program]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.afterBinding]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contexts_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.public_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.initialized]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.initialized] do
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
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized PBS prefix assumes an independent polynomial, geometry, draw, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned] do
      unless counts.getD forbidden 0 = 0 do
        throwError "native PBS prefix substitutes initialized batch execution"

namespace NativeGoldPbsEntryProgramCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldPbsHadamardEntry
private def row : NativeGoldPackedZeroWire.Row := ⟨[0,0,0,0],by decide⟩
private def opening : NativeGoldPcsOpening.Opening := ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
private def proof : Proof Nat Nat :=
  ⟨sources,⟨List.range 17,by decide⟩,⟨[70,71],by decide⟩,
    ⟨⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,⟨List.replicate 33 row,by change 33 < 2^64; decide⟩,
      ⟨List.replicate 33 opening,by change 33 < 2^64; decide⟩⟩⟩
private def execution : Execution := ⟨⟨fun _ => false,fun _ => false,fun _ => none⟩,parent,0,0,0⟩
private def choose : NativeGoldPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def actual (proof : Proof Nat Nat) := (OracleProgram.run (program pp setup statement proof execution choose ()) world).run
private def phase (result : Outcome Unit) : Nat := match result with
  | .bindingRejected => 0
  | .configurationRejected _ => 1
  | .childrenRejected _ => 2
  | .keyRejected _ => 3
  | .constructionRejected _ => 4
  | .entered _ _ _ _ => 5
example : phase (actual proof).1 = 5 := by decide +kernel
example : (actual proof).2.length = 73 := by decide +kernel
example : phase (actual {proof with ntt := ⟨List.range 16,by decide⟩}).1 = 2 := by decide +kernel
example : (actual {proof with ntt := ⟨List.range 16,by decide⟩}).2.length = 39 := by decide +kernel
example : phase (actual {proof with decomposition := ⟨[70],by decide⟩}).1 = 2 := by decide +kernel
example : (actual {proof with decomposition := ⟨[70],by decide⟩}).2.length = 39 := by decide +kernel
example : phase (actual {proof with sources.inputs := roots 1}).1 = 0 := by decide +kernel
example : (actual {proof with sources.inputs := roots 1}).2.length = 22 := by decide +kernel
private def enteredKeys (result : Outcome Unit) : Option Nat := match result with
  | .entered _ keys _ _ => some keys.val.length
  | _ => none
example : enteredKeys (actual proof).1 = some 16 := by decide +kernel
private def enteredParent (result : Outcome Unit) : Option InputIndexedOracle.Input := match result with
  | .entered _ _ built _ => some built.context.parent.input
  | _ => none
example : enteredParent (actual proof).1 = some (NativeGoldPbsInnerBinding.append parent setup statement sources (roots 17)).input := by decide +kernel
end NativeGoldPbsEntryProgramCases
