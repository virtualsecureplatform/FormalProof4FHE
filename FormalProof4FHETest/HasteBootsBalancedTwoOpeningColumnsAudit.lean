module
import all FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns
import Lean
import all FormalProof4FHE.HasteBoots.NativeBrakedownCalibration

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.miss

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.balanced

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.pair_nnreal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.pair_nnreal

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.coe_miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.coe_miss

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.pair_ennreal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.pair_ennreal

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.adaptive_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.adaptive_bound

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.final_source_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.final_source_rate

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.main_source_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.main_source_rate

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.final_source_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.final_source_bound

/-- info: 'FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.main_source_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.main_source_bound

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
  requires ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.pair_nnreal
    [``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.miss, ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.balanced, ``pow_le_pow_left₀]
  requires ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.coe_miss
    [``ENNReal.coe_div]
  requires ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.pair_ennreal
    [``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.pair_nnreal, ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.coe_miss]
  requires ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.adaptive_bound
    [``FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns.product_bound, ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.pair_ennreal, ``Code.dist_le_card, ``Code.dist_eq_minDist]
  requires ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.final_source_bound
    [``FormalProof4FHE.HasteBoots.BlockCode.minDist, ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.adaptive_bound, ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.final_source_rate]
  requires ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.main_source_bound
    [``FormalProof4FHE.HasteBoots.BlockCode.minDist, ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.adaptive_bound, ``FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns.main_source_rate]

open FormalProof4FHE.HasteBoots in
example : 2^NativeBrakedownCalibration.height .goldilocks .finalSource = 32 ∧
    NativeBrakedownCalibration.message .goldilocks .finalSource = 8 ∧
    PCSParameters.distance (NativeBrakedownCalibration.height .goldilocks .finalSource)
      (NativeBrakedownCalibration.message .goldilocks .finalSource) = 25 := by decide +kernel

open FormalProof4FHE.HasteBoots in
example : 2^NativeBrakedownCalibration.height .goldilocks .source = 512 ∧
    PCSParameters.distance (NativeBrakedownCalibration.height .goldilocks .source)
      (NativeBrakedownCalibration.message .goldilocks .source) = 257 := by decide +kernel
