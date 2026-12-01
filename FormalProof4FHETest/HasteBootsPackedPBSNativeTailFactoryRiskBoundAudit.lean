module
import all FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound.safe_tail_probability_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound.safe_tail_probability_le

/-- info: 'FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound.charged_output_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound.charged_output_le

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

run_cmd do
  for (theoremName, probabilities, charges, outputs, claims, tails) in
      [(``FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound.safe_tail_probability_le, 1, 0, 0, 0, 1),
       (``FormalProof4FHE.HasteBoots.PackedPBSNativeTailFactoryRiskBound.charged_output_le, 2, 1, 1, 1, 0)] do
    let declaration ← getConstInfo theoremName
    liftTermElabM do
      forallTelescopeReducing declaration.type fun arguments conclusion => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [``prEvent,
              `FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionAssociation.SourceAssociation,
              ``FormalProof4FHE.HasteBoots.DecodedKnownInput.parameters,
              ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.nttParameters,
              ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.linearParameters,
              ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.zeroParameters,
              ``FormalProof4FHE.HasteBoots.PaddedStageSourceInterpretation.publicZeroParameters,
              ``FormalProof4FHE.HasteBoots.RectangularLookupSourceInterpretation.squareParameters,
              ``FormalProof4FHE.HasteBoots.ExecutedHonestProductKey.parameters] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native tail rate assumes a failure probability or routing certificate in {localDeclaration.userName}"
          for forbidden in [``FormalProof4FHE.HasteBoots.HonestControlKeySetup.Receipt,
              ``FormalProof4FHE.HasteBoots.HonestSetupContinuation.Ready,
              ``FormalProof4FHE.HasteBoots.CheckpointExecution.Audited] do
            if localDeclaration.type.getAppFn.isConstOf forbidden then
              throwError "native tail rate must recover its actual setup/history invariants"
        for forbidden in [`setupParameters, `setupGeometry, `honestDegree, `honestMargin, `honestFits,
            `inputGeometry, `coefficientRouting, `evaluationRouting, `knownRouting, `lookupRouting,
            `compareTags, `compareSourceSymbols, `slotOrder, `publicTables, `full, `associated] do
          if names.contains forbidden then
            throwError "native tail rate must construct {forbidden}"
        for required in [`tailSource, `tailHelper, `tailFits, `tailHelperFits, `rawInputBase,
            `rawFinalBase, `rawProductBase, `rawReconstructionBase, `rawExtractionBase,
            `rawCompareConfig, `publicKey, `publicInput, `restricted] do
          unless names.contains required do
            throwError "native tail rate lost actual model argument {required}"
        let counts := constantCounts conclusion
        for (name, expected) in [(``prEvent, probabilities),
            (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtractionHistoryProgram.charge, charges),
            (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicOutput.wrong, outputs),
            (``FormalProof4FHE.HasteBoots.PackedPBSJointSetupPublicOutput.wrongClaim, claims),
            (``FormalProof4FHE.HasteBoots.RetainedCanonicalOutput.Wrong, tails),
            (``FormalProof4FHE.HasteBoots.CheckpointCollision.Bad, 1),
            (``FormalProof4FHE.HasteBoots.RequestLookupPairMiddle.errorBudget, 3)] do
          unless counts.getD name 0 = expected do
            throwError "native tail conclusion: expected {expected} occurrences of {name}, got {counts.getD name 0}"
        for required in [``FormalProof4FHE.HasteBoots.PackedPBSJointSetupExtraction.witness,
            ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.known,
            ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.ntt,
            ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.product,
            ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.reconstruction,
            ``FormalProof4FHE.HasteBoots.KeySwitchSourceFactories.extraction,
            ``FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry.geometry,
            ``FormalProof4FHE.HasteBoots.RadixComparisonParameters.configure,
            ``FormalProof4FHE.HasteBoots.AuthenticatedZeroCheck.nativeScheme,
            ``FormalProof4FHE.HasteBoots.PublicAccumulatorLog.factory] do
          unless counts.getD required 0 > 0 do
            throwError "native tail reduction lost actual constructor {required}"
