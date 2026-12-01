module
import all FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction
import Lean
import all FormalProof4FHE.HasteBoots.NativeBrakedownCalibration

/-- info: 'FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.code

/-- info: 'FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.distance

/-- info: 'FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.rate

/-- info: 'FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.rate_gt_nnreal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.rate_gt_nnreal

/-- info: 'FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.rate_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.rate_gt

/-- info: 'FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.words

/-- info: 'FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.shared_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.shared_probability

/-- info: 'FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.obstruction

/-- info: 'FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.no_small_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.no_small_bound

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
  requires ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.code
    [``FormalProof4FHE.HasteBoots.BlockCode.code, ``FormalProof4FHE.HasteBoots.NativeFields.Goldilocks]
  requires ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.distance
    [``FormalProof4FHE.HasteBoots.BlockCode.minDist]
  requires ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.words
    [``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.masked_word, ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.distance]
  requires ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.shared_probability
    [``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.shared_probability]
  requires ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.obstruction
    [``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.words, ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.decode_repeated_zero, ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.shared_probability]
  requires ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.no_small_bound
    [``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.obstruction, ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.rate_gt]
  let witness ← getConstInfo ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.words
  liftTermElabM do
    forallTelescope witness.type fun arguments _ => do
      unless arguments.size == 1 do
        throwError "native-geometry obstruction must construct its word, not assume a counterexample"
  let statement ← getConstInfo ``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.no_small_bound
  let counts := constants statement.type
  for dependency in [``FormalProof4FHE.HasteBoots.GoldNative128DecoderObstruction.code,
      ``FormalProof4FHE.HasteBoots.CommonSource.decode,
      ``FormalProof4FHE.HasteBoots.ColumnOpening.Agrees, ``SampleableType] do
    unless counts.getD dependency 0 > 0 do
      throwError "obstruction must retain the real block code, fixed decoder and explicit uniform column sampler"

open FormalProof4FHE.HasteBoots in
example : NativeBrakedownCalibration.polynomialSize = 1024 ∧
    NativeBrakedownCalibration.lweDimension = 728 := by decide +kernel

open FormalProof4FHE.HasteBoots in
example : NativeBrakedownCalibration.roleVariables .goldilocks .source = 19 ∧
    NativeBrakedownCalibration.left .goldilocks .source = 9 ∧
    2^NativeBrakedownCalibration.height .goldilocks .source = 512 ∧
    NativeBrakedownCalibration.message .goldilocks .source = 256 ∧
    NativeBrakedownCalibration.testWidth .goldilocks .source = 4 ∧
    NativeBrakedownCalibration.radius .goldilocks .source = 85 := by decide +kernel
