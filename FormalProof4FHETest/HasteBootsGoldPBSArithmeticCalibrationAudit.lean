module
import all FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.dimensions

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening_le

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening_coe

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.pair_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.pair_coe

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.fixed_pair_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.fixed_pair_budget

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.identity_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.identity_coe

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.coefficient_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.coefficient_ledger

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.scalarPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.scalarPart_le

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.finiteBudget_le_132' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.finiteBudget_le_132

/-- info: 'FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.budget_le_132' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.budget_le_132

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

-- Freeze the role coefficients independently of the stage-expression body.
example (s h f fh : ℕ) :
    FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.finiteBudget s h f fh =
      300*FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening .source s +
      32*FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening .helper h +
      112*FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening .finalSource f +
      13*FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening .finalHelper fh +
      FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.scalarPart :=
  FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.coefficient_ledger s h f fh

run_cmd do
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.budget_le_132
  liftTermElabM do
    forallTelescopeReducing declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``prEvent, ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.budget,
            ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.opening,
            ``FormalProof4FHE.HasteBoots.TupleLookupPair.error] do
          unless counts.getD forbidden 0 = 0 do
            throwError "Gold numerical ledger must derive every rate and its final bound"
      for required in [`sourceQueries, `helperQueries, `finalQueries, `finalHelperQueries,
          `sourceEnough, `helperEnough, `finalEnough, `finalHelperEnough] do
        unless names.contains required do
          throwError "Gold ledger lost an explicit trusted role quota {required}"
      unless (constantCounts conclusion).getD ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.budget 0 = 1 do
        throwError "Gold ledger must bound the complete numerical budget"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.finiteBudget
  match declaration with
  | .defnInfo definition =>
      let counts := constantCounts definition.value
      unless counts.getD ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.blind 0 = 2 &&
          counts.getD ``FormalProof4FHE.HasteBoots.GoldPBSArithmeticCalibration.tail 0 = 1 do
        throwError "Gold ledger must retain both blind estimates and one complete canonical tail"
  | _ => throwError "Gold budget must have its explicit numerical definition"
