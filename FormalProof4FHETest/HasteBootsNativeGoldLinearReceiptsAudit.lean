module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldLinearProgramAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.record

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.openings_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.openings_log

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.accepted

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.radix_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.radix_log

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.record
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.initialized_count, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Facts.calls]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.openings_log
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.afterQuery]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.accepted
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace.receipts, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.openings_log, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record.checked]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.radix_log
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.afterLinear]
  let counts := constants (← getConstInfo ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record.mk).type
  for dependency in [``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Receipt.call, ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Call.index, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Context.sources, ``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.Proof.values, ``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.Proof.openings, ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked] do
    unless counts.getD dependency 0 > 0 do
      throwError "original linear record must retain literal native getters and checked execution"

namespace OriginalLinearReceiptCases
open FormalProof4FHE.HasteBoots
private def firstOpening : NativeGoldPcsOpening.Opening :=
  { NativeGoldLinearCases.opening with test := ⟨[7],by decide⟩ }
private def secondOpening : NativeGoldPcsOpening.Opening :=
  { NativeGoldLinearCases.opening with test := ⟨[8],by decide⟩ }
private def aliases : NativeGoldLinearProgram.Context :=
  { NativeGoldLinearProgramCases.ctx with
    sources := ⟨[NativeGoldLinearCases.source,NativeGoldLinearCases.source],by decide⟩
    proof := ⟨⟨[NativeGoldLinearCases.rawZeroRow,NativeGoldLinearCases.zeroRow],by decide⟩,
      ⟨[firstOpening,secondOpening],by decide⟩⟩ }

-- Equal source objects keep both original raw rows, openings and ordinals.
example : ((NativeGoldLinearProgram.items aliases).zipIdx 0).map (fun item =>
    (item.2,item.1.1.2.val.map Fin.val,item.1.2.test.val.map Fin.val)) =
    [(0,[18446744069414584321,0],[7]),(1,[0,0],[8])] := by decide +kernel

-- Zip truncation cannot justify a successful run with a missing source row
-- or opening: the actual count gate rejects both cases.
example : let shortened := { aliases with proof.openings := ⟨[firstOpening],by decide⟩ }
    ((NativeGoldLinearProgram.items shortened).length,NativeGoldLinearWire.counts shortened.sources shortened.proof) = (1,false) := by decide +kernel
example : let shortened := { aliases with proof.values := ⟨[NativeGoldLinearCases.rawZeroRow],by decide⟩ }
    ((NativeGoldLinearProgram.items shortened).length,NativeGoldLinearWire.counts shortened.sources shortened.proof) = (1,false) := by decide +kernel
end OriginalLinearReceiptCases
