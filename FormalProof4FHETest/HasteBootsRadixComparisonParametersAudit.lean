module
import all FormalProof4FHE.HasteBoots.RadixComparisonParameters
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.RadixComparisonParameters.slots_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RadixComparisonParameters.slots_cover

/-- info: 'FormalProof4FHE.HasteBoots.RadixComparisonParameters.slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RadixComparisonParameters.slots

/-- info: 'FormalProof4FHE.HasteBoots.RadixComparisonParameters.tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RadixComparisonParameters.tables

/-- info: 'FormalProof4FHE.HasteBoots.RadixComparisonParameters.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RadixComparisonParameters.full

/-- info: 'FormalProof4FHE.HasteBoots.RadixComparisonParameters.inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RadixComparisonParameters.inactive

/-- info: 'FormalProof4FHE.HasteBoots.RadixComparisonParameters.driver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RadixComparisonParameters.driver

/-- info: 'FormalProof4FHE.HasteBoots.RadixComparisonParameters.multiplicities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RadixComparisonParameters.multiplicities

/-- info: 'FormalProof4FHE.HasteBoots.RadixComparisonParameters.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.RadixComparisonParameters.basis
open Lean Elab Command Meta

private partial def countConstant (name : Name) (expression : Expr) : Nat :=
  (if expression.isConstOf name then 1 else 0) +
    match expression with
    | .app fn arg => countConstant name fn + countConstant name arg
    | .lam _ type body _ | .forallE _ type body _ => countConstant name type + countConstant name body
    | .letE _ type value body _ => countConstant name type + countConstant name value + countConstant name body
    | .mdata _ body | .proj _ _ body => countConstant name body
    | _ => 0


run_cmd do
  for (theoremName, required) in
      [(``FormalProof4FHE.HasteBoots.RadixComparisonParameters.slots,
        [``FormalProof4FHE.HasteBoots.RadixComparisonParameters.configure,
         ``FormalProof4FHE.HasteBoots.RadixLookupSources.comparisonSlots]),
       (``FormalProof4FHE.HasteBoots.RadixComparisonParameters.tables,
        [``FormalProof4FHE.HasteBoots.RadixComparisonParameters.configure,
         ``FormalProof4FHE.HasteBoots.RadixLookupSources.publicTable,
         ``FormalProof4FHE.HasteBoots.RadixCanonicity.modulusDigit])] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun _ conclusion => do
        for name in required do
          unless countConstant name conclusion = 1 do
            throwError "trusted radix constructor lost its literal statement field {name}"
