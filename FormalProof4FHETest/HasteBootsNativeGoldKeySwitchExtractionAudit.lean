module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchTablesAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.shape

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Terminal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Terminal

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.factors' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.factors

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Work' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Work

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.items

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.openings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.openings

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.afterZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.afterZero

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized_equalities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized_equalities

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.extraction,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.steps,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.initial,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.afterZero]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFold.evaluate,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.check,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsWire.fromPairs]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.openings
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.items]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized_equalities
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.initialized]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized_equalities] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized key-switch endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace NativeGoldKeySwitchExtractionCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldKeySwitchCases
open NativeGoldKeySwitchTableCases
open NativeGoldKeySwitchExtraction
private def identity : NativeGoldMatrix.Matrix := ⟨4,(List.range 16).map (fun i => if i/4 = i%4 then 1 else 0)⟩
private def zero : NativeGoldMatrix.Matrix := ⟨4,List.replicate 16 0⟩
private def query (cell : ℕ) : List NativeGoldCoefficientsQuery.Pair :=
  (List.range 3).map (fun bit => if cell/2^bit%2 = 0 then ⟨identity,zero⟩ else ⟨zero,identity⟩)
private def increment : NativeGoldPackedFold.Table := ⟨3,4,(List.range 32).map NativePrimeRequest.goldWord⟩
private def terminal (requested : NativeGoldKeySwitchWire.Input) (cell : ℕ) : Option Terminal := do
  let values ← NativeGoldPackedFold.evaluate increment (query cell)
  let value ← NativeGoldNttRelationData.vector values
  let tables ← NativeGoldKeySwitchTables.extraction requested
  let input := {requested with proof := {requested.proof with extraction := {requested.proof.extraction with value := value}}}
  prepare ⟨input,NativeGoldKeySwitchCases.tables,parent,13,0,0,0⟩ tables ⟨query cell,List.replicate 4 0,List.replicate 4 1⟩
example : (terminal small 0).isSome = true ∧ (terminal small 1).isSome = true ∧ (terminal small 3).isSome = true ∧ (terminal small 4).isSome = true := by decide +kernel
private def changeMask (position : ℕ) : NativeGoldKeySwitchWire.Input :=
  {small with outputA := ⟨small.outputA.val.set position (NativeGoldArithmetic.add (small.outputA.val[position]?.getD 0) 1),by rw [List.length_set]; exact small.outputA.property⟩}
example : (terminal (changeMask 0) 0).isNone = true := by decide +kernel
example : (terminal (changeMask 1) 3).isNone = true := by decide +kernel
example : (terminal (changeMask 10) 1).isNone = true := by decide +kernel
example : (terminal {small with outputB := NativeGoldArithmetic.add small.outputB 1} 4).isNone = true := by decide +kernel
end NativeGoldKeySwitchExtractionCases
