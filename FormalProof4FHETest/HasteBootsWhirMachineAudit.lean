module
import all FormalProof4FHE.HasteBoots.WhirMachinePrefixes

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachinePrefixes.protocol13_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachinePrefixes.protocol13_work

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachinePrefixes.protocol14_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachinePrefixes.protocol14_work

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachinePrefixes.hash_all_or_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachinePrefixes.hash_all_or_none

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachinePrefixes.collision_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachinePrefixes.collision_rate

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachinePrefixes.pow_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachinePrefixes.pow_queries

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachinePrefixes.grinding_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachinePrefixes.grinding_factors

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachinePrefixes.grind_result' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachinePrefixes.grind_result

/-- info: 'FormalProof4FHE.HasteBoots.WhirMachinePrefixes.grind_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.WhirMachinePrefixes.grind_bound

open FormalProof4FHE.HasteBoots.WhirMachinePrefixes
open FormalProof4FHE.HasteBoots.InputIndexedOracle

private def testDigest (b : Byte) : Fin 64 → Byte :=
  fun i => if i = 2 then b else 0

example : powPass 64 (testDigest 63) ∧ ¬ powPass 64 (testDigest 64) ∧
    powPass 128 (testDigest 127) ∧ ¬ powPass 128 (testDigest 128) := by
  unfold powPass testDigest
  decide

example : ¬ powPass 128 (fun i => if i = 1 then 1 else 0) := by
  unfold powPass
  decide
