module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleFirstTailSourceAudit
import all FormalProof4FHETest.HasteBootsNativeGoldAccumulatorWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.equality_fold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.equality_fold

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.returned

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.public_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.public_equality

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.factor_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.factor_values

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.terminal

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.equality_fold
    [``FormalProof4FHE.HasteBoots.PackedPublicEquality.nativeMixedTable_eq_flat,
     ``FormalProof4FHE.HasteBoots.FlatMatrixFold.foldAll_eq_cube,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.fold_cube,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.extend_index]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.returned
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.public_equality
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.equality_fold]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.terminal
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.returned,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.public_equality,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth.factor_values,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminalMeaning.accepted_reduced,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_zero]

namespace NativeGoldTerminalTruthCases
open FormalProof4FHE.HasteBoots
open NativeGoldAccumulatorCases
open NativeGoldTailSource
open NativeFields (Goldilocks)
private def points : Fin 2 → Fin 4 → Goldilocks := fun point coordinate => if point.val = coordinate.val%2 then 1 else 0
private def mixing : Fin 2 → Fin 2 → Goldilocks := fun row column => if row = column then 1 else 2
private noncomputable def publicSource := extend 2 4 (PackedPublicEquality.mixedTable points mixing)
private noncomputable def nativeSource (position : ℕ) : Fin 2 → Goldilocks :=
  if bound : position < 16 then PackedPublicEquality.nativeMixedTable points mixing ⟨position,bound⟩ else 0
private theorem source_eq : publicSource = nativeSource := by
  funext position lane
  have power : (2 : ℕ)^4 = 16 := by decide
  by_cases bound : position < 16
  · simp only [publicSource,extend,nativeSource,power,dite_eq_left bound]
    exact (congrFun (congrFun (PackedPublicEquality.nativeMixedTable_eq_flat points mixing) ⟨position,bound⟩) lane).symm
  · simp only [publicSource,extend,nativeSource,power,dite_eq_right bound]
example : List.ofFn (fold 2 base publicSource 0) = List.ofFn
    (PackedPublicEquality.evaluatePublic (base.map (NativeGoldPackedMeaning.pairValue 2)) points mixing) := by rw [source_eq]; decide +kernel
example : List.ofFn (fold 2 base publicSource 0) ≠ List.ofFn (fold 2 base.reverse publicSource 0) := by rw [source_eq]; decide +kernel
example : NativeGoldFirstCases.returnedClaim.equality.map NativeFieldRepresentation.goldValue = [0,0] ∧
    NativeGoldFirstCases.returnedClaim.expected.map NativeFieldRepresentation.goldValue = [0,0] := by decide +kernel
end NativeGoldTerminalTruthCases
