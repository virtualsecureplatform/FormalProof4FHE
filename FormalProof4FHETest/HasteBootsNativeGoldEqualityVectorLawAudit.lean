module
import all FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.points' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.points

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.points_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.points_apply

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_points' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_points

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.values

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.Miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.Miss

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.slice_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.slice_bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_miss_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_miss_bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.production_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.production_rate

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.points
    [``finProdFinEquiv,
     ``Equiv.curry]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_points
    [``SampleableType.prEvent_uniformSample_equiv]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.values
    [``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.values,
     ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.points]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.slice_bound
    [``FormalProof4FHE.HasteBoots.PackedZeroEquality.points_bound,
     ``FormalProof4FHE.HasteBoots.PackedZeroEquality.weighted_sum,
     ``FormalProof4FHE.HasteBoots.NativeFields.goldilocks_card]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_miss_bound
    [``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_points,
     ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.slice_bound,
     ``prEvent_exists_le_card_mul]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound
    [``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.eventual_le_uniform,
     ``FormalProof4FHE.HasteBoots.CausalStreamExposure.firstRead_fresh,
     ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_miss_bound]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.production_rate
    [``FormalProof4FHE.HasteBoots.NativeFields.goldilocksModulus,
     ``ENNReal.coe_le_coe]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.points,``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_points,``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.values,``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.slice_bound,``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.uniform_miss_bound,``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound,``FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.production_rate] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "native base-field endpoint uses unrelated uniform-coin soundness or extension-field assembly"

namespace NativeGoldEqualityVectorLawCases
open FormalProof4FHE.HasteBoots
open NativeGoldEqualityVectorLaw
example : List.ofFn (fun row : Fin 2 => List.ofFn (points 2 3 (fun index => (index.val : NativeFields.Goldilocks)) row)) =
    [[0,1,2],[3,4,5]] := by decide +kernel
example : (finProdFinEquiv ((3 : Fin 4),(7 : Fin 8))).val = 31 := rfl
example : List.ofFn (fun row : Fin 2 => List.ofFn (points 2 0 (fun index => Fin.elim0 index) row)) = [[],[]] := rfl
-- Repeated point values are retained in their separate native slots.
example : List.ofFn (fun row : Fin 2 => List.ofFn (points 2 2 (fun _ => (7 : NativeFields.Goldilocks)) row)) =
    [[7,7],[7,7]] := rfl
end NativeGoldEqualityVectorLawCases
