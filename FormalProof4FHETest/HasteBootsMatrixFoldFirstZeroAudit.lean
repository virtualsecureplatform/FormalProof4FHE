module
import all FormalProof4FHE.HasteBoots.MatrixFoldFirstZero
import Lean

import all FormalProof4FHE.HasteBoots.PackedLinearFirstZero
import all Mathlib.Algebra.Field.ZMod

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At.here' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At.here

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At.next

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.arity

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.tail_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.tail_list

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.fold

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.current

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.table_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.table_eq

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.table_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.table_heq

/-- info: 'FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.stopped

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
  requires ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.arity
    []
  requires ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.tail_list
    [``FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim.Query.toList]
  requires ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.fold
    [``FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim.Query.fold]
  requires ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.current
    [``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.tail_list]
  requires ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.table_heq
    [``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.arity, ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.table_eq]
  requires ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.stopped
    [``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At.here, ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At.next, ``FormalProof4FHE.HasteBoots.MatrixFold.foldFirst]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At.here
  let counts := constants declaration.type
  unless counts.getD ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At 0 > 0 && counts.getD ``FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim.Query 0 > 0 do
    throwError "fold cut constructor must retain the original typed query"
  liftTermElabM do
    forallTelescope declaration.type fun arguments _ => do
      unless arguments.size == 6 do
        throwError "fold cut constructor must retain its original typed query and table indices"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At.next
  let counts := constants declaration.type
  unless counts.getD ``FormalProof4FHE.HasteBoots.MatrixFoldFirstZero.At 0 > 0 && counts.getD ``FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim.Query 0 > 0 do
    throwError "fold cut constructor must retain the original typed query"
  unless counts.getD ``FormalProof4FHE.HasteBoots.MatrixFold.foldFirst 0 > 0 do
    throwError "each cut step must fold the preceding original pair"
  liftTermElabM do
    forallTelescope declaration.type fun arguments _ => do
      unless arguments.size == 12 do
        throwError "fold cut constructor must retain its original typed query and table indices"

namespace FirstZeroCases
open FormalProof4FHE.HasteBoots
open PackedSumcheckSubclaim (Query)
private instance : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
private abbrev F := ZMod 5
private def low : MatrixFold.Pair (F := F) (Lane := Fin 1) := fun bit _ _ => if bit then 0 else 1
private def high : MatrixFold.Pair (F := F) (Lane := Fin 1) := fun bit _ _ => if bit then 1 else 0
private def query : Query F 1 2 := .cons low (.cons high .nil)
private def later : MatrixFold.Cube 2 → Fin 1 → F := fun cell _ => if cell.2.1 then 0 else 1
private def early : MatrixFold.Cube 2 → Fin 1 → F := fun cell _ => if cell.1 then 1 else 0
private def middle := MatrixFold.foldFirst low later
private def tail : Query F 1 1 := .cons high .nil
private theorem cut : MatrixFoldFirstZero.At query later 1 tail middle := .next low tail later tail middle (.here tail middle)
-- The current table depends on the first pair; zeroing occurs only at the second pair.
example : (middle (false,()) 0,middle (true,()) 0) = (1,0) := by decide +kernel
example : MatrixFold.foldFirst high middle () 0 = 0 := by decide +kernel
example : query.toList[1]? = some high := MatrixFoldFirstZero.current cut
example : (query.fold early 0,query.fold later 0) = (0,0) := by decide +kernel
-- Changing a future pair preserves this intermediate table but can change the final result.
private def changed : Query F 1 2 := .cons low (.cons low .nil)
private theorem otherCut : MatrixFoldFirstZero.At changed later 1 (.cons low .nil) middle :=
  .next low (.cons low .nil) later (.cons low .nil) middle (.here _ _)
example : query.fold later 0 = 0 ∧ changed.fold later 0 = 1 := by decide +kernel
example : HEq middle middle := MatrixFoldFirstZero.table_heq cut otherCut rfl rfl
-- Noncommuting raw matrix order is retained: later matrices act on the left.
private def a : MatrixFold.Pair (F := F) (Lane := Fin 2) := fun bit row column =>
  if bit then 0 else if row.val = 0 ∧ column.val = 1 then 1 else 0
private def b : MatrixFold.Pair (F := F) (Lane := Fin 2) := fun bit row column =>
  if bit then 0 else if row.val = 1 ∧ column.val = 0 then 1 else 0
private def vector : MatrixFold.Cube 2 → Fin 2 → F := fun _ lane => if lane.val = 0 then 1 else 0
example : ((Query.cons a (Query.cons b Query.nil)).fold vector 0,
    (Query.cons b (Query.cons a Query.nil)).fold vector 0) = (0,1) := by decide +kernel
example : MatrixFold.foldFirst a vector (false,()) 0 = 0 ∧ MatrixFold.foldFirst b vector (false,()) 1 = 1 := by decide +kernel
private def sources : Fin 2 → MatrixFold.Cube 2 → Fin 1 → F := fun factor => if factor.val = 0 then 0 else later
private def relations : List (PackedLinear.Relation F (Fin 2)) := [[(1,0)],[(1,1)]]
private theorem firstZero : PackedLinear.residual ([(1,0)] : PackedLinear.Relation F (Fin 2)) sources = 0 := by
  funext cell lane
  simp [PackedLinear.residual,PackedLinear.evaluate,sources]
private theorem secondValue : PackedLinear.residual ([(1,1)] : PackedLinear.Relation F (Fin 2)) sources = later := by
  funext cell lane
  simp [PackedLinear.residual,PackedLinear.evaluate,sources]
private theorem secondNonzero : PackedLinear.residual ([(1,1)] : PackedLinear.Relation F (Fin 2)) sources ≠ 0 := by
  intro equal
  apply (by decide +kernel : later (false,(false,())) 0 ≠ 0)
  exact congrFun (congrFun (secondValue.symm.trans equal) (false,(false,()))) 0
-- The selector skips the true first relation before any query is inspected.
example : PackedLinearFirstZero.select relations sources = some [(1,1)] := by
  rw [show relations = [[(1,0)],[(1,1)]] from rfl,PackedLinearFirstZero.select]
  rw [ite_eq_right (fun different => different firstZero),PackedLinearFirstZero.select]
  exact ite_eq_left secondNonzero

example : Nonempty (PackedLinearFirstZero.Stop query relations sources) := by
  apply PackedLinearFirstZero.stopped
  · intro holds
    exact secondNonzero (holds [(1,1)] (by simp [relations]))
  · intro relation member
    simp only [relations,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · rw [firstZero]
      exact PackedLinear.fold_zero query
    · rw [secondValue]
      funext lane
      fin_cases lane
      decide +kernel
end FirstZeroCases
