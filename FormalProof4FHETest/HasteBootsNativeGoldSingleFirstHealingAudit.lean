module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleFirstDataAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.honest

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.reducedTables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.reducedTables

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.SourceIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.SourceIdentity

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.Recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.Recovery

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning.initialized,
     ``FormalProof4FHE.HasteBoots.PackedZeroFirst.reduce_honest,
     ``FormalProof4FHE.HasteBoots.PackedZeroFirst.reduced_expression,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.first_degree,
     ``FormalProof4FHE.HasteBoots.PackedZeroFirst.boundary_distinct,
     ``FormalProof4FHE.HasteBoots.PackedSumcheckProbability.agreement_card,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.fieldVector_rebuild]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstPublicEquality.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.SourceIdentity,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.Recovery,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized first endpoint assumes independent polynomial, metadata, draw, mixing, source or authentication certificates"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single first endpoint uses an initialized batch execution endpoint"

namespace NativeGoldFirstHealingCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier
open NativeGoldFirstCases
open NativeFields (Goldilocks)
open scoped BigOperators
private theorem healing_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : Machine)
    (machineAt : machine = (execute shape proof fuel (initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : NativeGoldPackedShape.Admitted shape,
      NativeGoldSingleFirstMeaning.Contract world shape proof machine.inner info admitted ∧
      ∃ draw first claim points, ∃ facts : NativeGoldSingleFirstData.Facts world shape proof machine.inner draw first claim points,
        ∃ (count : proof.first.val.length = shape.width.val)
          (widths : ∀ message ∈ proof.first.val, message.val.length = info.degree+1),
          NativeGoldSingleFirstHealing.SourceIdentity world shape proof machine.inner admitted draw first claim points facts ∧
          NativeGoldSingleFirstHealing.Recovery world shape proof machine.inner info admitted draw first claim points facts count widths := by
  subst machine
  exact NativeGoldSingleFirstHealing.initialized parent shape proof fuel world output finished
private noncomputable def component : Polynomial Goldilocks :=
  NativeGoldBaseInterpolation.polynomial 6 row.val (by decide) - Polynomial.C 1
private def matrix : Fin 2 → Fin 2 → Goldilocks :=
  NativeGoldPackedFirstReduction.mixingValue 2 machine.inner.state.mixing (by decide +kernel)
private theorem atFour : component.eval 4 = 23 := by
  have node : (NativeGoldBaseInterpolation.polynomial 6 row.val (by decide)).eval 4 = 24 :=
    NativeGoldBaseInterpolation.polynomial_node 6 row.val (by decide) (by decide) ⟨4,by decide⟩
  rw [component,Polynomial.eval_sub,Polynomial.eval_C,node]
  decide +kernel
private theorem atFive : component.eval 5 = 119 := by
  have node : (NativeGoldBaseInterpolation.polynomial 6 row.val (by decide)).eval 5 = 120 :=
    NativeGoldBaseInterpolation.polynomial_node 6 row.val (by decide) (by decide) ⟨5,by decide⟩
  rw [component,Polynomial.eval_sub,Polynomial.eval_C,node]
  decide +kernel
example : component.eval 4 ≠ 0 := by rw [atFour]; decide +kernel
example : component.eval 5 ≠ 0 := by rw [atFive]; decide +kernel
example : component ≠ 0 := by
  intro zero
  have evaluated := atFour
  rw [zero,Polynomial.eval_zero] at evaluated
  exact (by decide : (0 : Goldilocks) ≠ 23) evaluated
example : PackedZeroMixing.RowHides (fun _ : Fin 2 => component) (matrix 0,4) := by
  change (∑ point : Fin 2, matrix 0 point * component.eval 4) = 0
  rw [atFour]
  decide +kernel
example : PackedZeroMixing.RowHides (fun _ : Fin 2 => component) (matrix 1,5) := by
  change (∑ point : Fin 2, matrix 1 point * component.eval 5) = 0
  rw [atFive]
  decide +kernel
example : ¬PackedZeroFirst.Boundary (NativePackedInterpolation.nodes NativeFields.goldilocksModulus (by decide : 2*2 ≤ NativeFields.goldilocksModulus))
    (fun _ : Fin 2 => (Polynomial.C (1 : Goldilocks))) := by
  intro checked
  have atZero := checked 0 false 0
  simp only [Polynomial.eval_C,one_ne_zero] at atZero
example : ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : NativeGoldPackedShape.Admitted shape,
    NativeGoldSingleFirstMeaning.Contract world shape proof machine.inner info admitted ∧
    ∃ draw first claim points, ∃ facts : NativeGoldSingleFirstData.Facts world shape proof machine.inner draw first claim points,
      ∃ (count : proof.first.val.length = shape.width.val)
        (widths : ∀ message ∈ proof.first.val, message.val.length = info.degree+1),
        NativeGoldSingleFirstHealing.SourceIdentity world shape proof machine.inner admitted draw first claim points facts ∧
        NativeGoldSingleFirstHealing.Recovery world shape proof machine.inner info admitted draw first claim points facts count widths :=
  healing_from_machine parent shape proof 12 world machine rfl output finished
end NativeGoldFirstHealingCases
