module
import all FormalProof4FHE.HasteBoots.FixedDecoderObstruction
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.minimum_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.minimum_word

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.support

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask_zero_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask_zero_distance

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask_word_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask_word_distance

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.no_nearby' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.no_nearby

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.decode_repeated_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.decode_repeated_zero

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.masked_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.masked_word

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.agrees_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.agrees_smul

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.shared_smul_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.shared_smul_iff

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.shared_probability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.shared_probability

/-- info: 'FormalProof4FHE.HasteBoots.FixedDecoderObstruction.combine_repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.FixedDecoderObstruction.combine_repeated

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
  requires ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.minimum_word
    [``Nat.sInf_mem, ``Submodule.sub_mem]
  requires ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask_zero_distance
    [``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask, ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.support]
  requires ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask_word_distance
    [``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask, ``Finset.card_sdiff_of_subset]
  requires ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.no_nearby
    [``Code.minDist_le_dist, ``hammingDist_triangle]
  requires ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.decode_repeated_zero
    [``FormalProof4FHE.HasteBoots.CommonSource.decode_fallback, ``FormalProof4FHE.HasteBoots.CommonSource.row_distance_le]
  requires ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.masked_word
    [``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.minimum_word, ``Finset.exists_subset_card_eq, ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask_zero_distance, ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.mask_word_distance, ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.no_nearby]
  requires ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.shared_smul_iff
    [``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.agrees_smul]
  requires ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.shared_probability
    [``FormalProof4FHE.HasteBoots.ColumnOpening.probability_eq, ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.shared_smul_iff]
  requires ``FormalProof4FHE.HasteBoots.FixedDecoderObstruction.combine_repeated
    [``FormalProof4FHE.HasteBoots.StructuredOpening.combine, ``Finset.sum_smul]
