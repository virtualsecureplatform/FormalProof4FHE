module
import all FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.words

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.words_ofFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.words_ofFn

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.words_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.words_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.expression_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.expression_three

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.checked

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.expression_three
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.checked
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.lane_checked,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.evaluate_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.expression_three]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.checked]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldMatrixWeights.QueryValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.WrongValue,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized extraction assumes an independent source, query, polynomial, geometry, draw, authentication or security certificate"

namespace NativeGoldExtractionTerminalCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldExtractionTerminalMeaning
private def row (word : NativeFieldRepresentation.GoldWord) : NativeLookupRequestWire.Row := ⟨List.replicate 4 word,by rw [List.length_replicate]; decide⟩
private def claim (expected equality : NativeFieldRepresentation.GoldWord) : NativeGoldPackedZeroVerifier.Subclaim :=
  ⟨[],List.replicate 4 expected,List.replicate 4 equality⟩
example : NativeGoldPackedTerminal.check (NativeGoldMonomialWire.productShape (pp 0)) (claim 16 2) [row 3,row 5,row 7] = true := by decide +kernel
example : NativeGoldPackedTerminal.check (NativeGoldMonomialWire.productShape (pp 0)) (claim 15 2) [row 3,row 5,row 7] = false := by decide +kernel
-- A zero equality factor can hide a nonzero extraction cell; the event is retained.
example : NativeGoldPackedTerminal.check (NativeGoldMonomialWire.productShape (pp 0)) (claim 0 0) [row 3,row 5,row 7] = true := by decide +kernel
private def lazyThree : NativeFieldRepresentation.GoldWord := ⟨NativeFields.goldilocksModulus+3,by decide⟩
example : NativeGoldPackedTerminal.check (NativeGoldMonomialWire.productShape (pp 0)) (claim 16 2) [row lazyThree,row 5,row 7] = true ∧
    (row lazyThree).val ≠ (row 3).val := by decide +kernel
example : ∃ (firstSize : (row 3).val.length = (pp 0).width.val) (maskSize : (row 5).val.length = (pp 0).width.val)
    (targetSize : (row 7).val.length = (pp 0).width.val) (equalitySize : (claim 16 2).equality.length = (pp 0).width.val)
    (expectedSize : (claim 16 2).expected.length = (pp 0).width.val),
    ∀ lane, (words _ (row 3).val firstSize lane * words _ (row 5).val maskSize lane - words _ (row 7).val targetSize lane) *
      words _ (claim 16 2).equality equalitySize lane = words _ (claim 16 2).expected expectedSize lane :=
  checked _ _ _ _ _ (by decide +kernel)
end NativeGoldExtractionTerminalCases
