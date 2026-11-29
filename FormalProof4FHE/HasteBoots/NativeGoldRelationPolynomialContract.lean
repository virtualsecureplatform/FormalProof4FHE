module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
public import FormalProof4FHE.HasteBoots.NativeGoldPackedTerminalMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema
public import FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality
public import FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards
@[expose] public section

/-! Finite polynomial contracts recovered from acceptance of the actual
protocol-12 canonical relation caller. Actual raw guards supply all schema,
factor getters, public EQ/expected getters, and checked degrees. No incoming
polynomial, terminal-equality or authentication certificate is used. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract
open NativeGoldRelationVerification
open NativeGoldRelationPreflight (Prepared)
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldPcsWire (Query)
open NativeTranscript (Transcript)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex factorWord)
open InputIndexedOracle (World)
open OracleProgram (run)

theorem terminal {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ (admitted : NativeGoldPackedShape.Admitted ctx.shape) (count : ctx.proof.values.val.length = ctx.shape.numFactors.val)
      (widths : ∀ row ∈ ctx.proof.values.val, row.val.length = ctx.shape.width.val)
      (equalitySize : claim.equality.length = ctx.shape.width.val) (expectedSize : claim.expected.length = ctx.shape.width.val),
      PackedZeroTerminal.check (arity ctx.shape) (coefficient ctx.shape) (factorIndex ctx.shape admitted)
        (fun factor lane => goldValue (factorWord ctx.shape ctx.proof.values.val count widths factor lane))
        (NativeGoldPackedTerminalMeaning.fieldVector ctx.shape.width.val claim.equality equalitySize)
        (NativeGoldPackedTerminalMeaning.fieldVector ctx.shape.width.val claim.expected expectedSize) = true := by
  have checked := (NativeGoldRelationAccepted.algebra_contract ctx choose memory world prepared machine claim query parent progress executed).2.1
  exact NativeGoldPackedTerminalMeaning.accepted_check ctx.shape claim ctx.proof.values.val checked

theorem reduced_terminal {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ (admitted : NativeGoldPackedShape.Admitted ctx.shape) (count : ctx.proof.values.val.length = ctx.shape.numFactors.val)
      (widths : ∀ row ∈ ctx.proof.values.val, row.val.length = ctx.shape.width.val)
      (equalitySize : claim.equality.length = ctx.shape.width.val) (expectedSize : claim.expected.length = ctx.shape.width.val),
      (fun lane => PackedSumcheckRound.expression (fun term => arity ctx.shape term+1) (coefficient ctx.shape)
        (PackedZeroFirst.reducedIndices (arity ctx.shape) (factorIndex ctx.shape admitted))
        (Sum.elim (fun factor => goldValue (factorWord ctx.shape ctx.proof.values.val count widths factor lane))
          (fun _ => NativeGoldPackedTerminalMeaning.fieldVector ctx.shape.width.val claim.equality equalitySize lane))) =
      NativeGoldPackedTerminalMeaning.fieldVector ctx.shape.width.val claim.expected expectedSize := by
  have checked := (NativeGoldRelationAccepted.algebra_contract ctx choose memory world prepared machine claim query parent progress executed).2.1
  exact NativeGoldPackedTerminalMeaning.accepted_reduced ctx.shape claim ctx.proof.values.val checked

theorem public_factor {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ points, machine.inner.state.equalities = [points] ∧
      ∃ (pointCount : points.length = ctx.shape.width.val)
        (pointWidths : ∀ point ∈ points, point.length = machine.inner.state.tail.length)
        (mixingSize : machine.inner.state.mixing.length = ctx.shape.width.val*ctx.shape.width.val),
        claim.equality.map goldValue = List.ofFn
          (FlatMatrixFold.foldAll (machine.inner.state.tail.map (NativeGoldPackedMeaning.pairValue ctx.shape.width.val))
            (PackedPublicEquality.nativeMixedTable
              (fun index => NativeGoldPackedPublicEqualityMeaning.pointValues ctx.shape.width.val machine.inner.state.tail
                (NativeGoldPackedZeroPublicFactor.pointWords ctx.shape.width.val machine.inner.state.tail.length points pointCount pointWidths index))
              (fun lane index => goldValue (NativeGoldPackedZeroPublicFactor.mixingWords ctx.shape.width.val machine.inner.state.mixing mixingSize lane index)))) := by
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  have meaning := NativeGoldSinglePublicEquality.initialized prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world claim complete
  dsimp only at meaning
  rw [←machineAt] at meaning
  exact meaning

theorem native_metadata {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ bound info, NativeGoldSingleZeroWire.begin prepared.parent ctx.shape ctx.proof.zero = .ok (bound,info) ∧
      NativeGoldPackedZeroPreflight.metadata ctx.shape = some info := by
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  obtain ⟨bound,info,accepted,_⟩ := NativeGoldSingleZeroReturned.returned prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] complete
  exact ⟨bound,info,accepted,(NativeGoldSingleZeroWire.begin_spec prepared.parent bound ctx.shape ctx.proof.zero info accepted).1⟩

theorem message_guards {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata ctx.shape = some info ∧
      ctx.proof.zero.first.val.length = ctx.shape.width.val ∧
      (∀ message ∈ ctx.proof.zero.first.val, message.val.length = info.degree+1) ∧
      ctx.proof.zero.rest.val.length = info.reduced.numVariables.val ∧
      ∀ message ∈ ctx.proof.zero.rest.val, message.val.length = info.tailDegree+1 := by
  obtain ⟨bound,info,begun,metadata⟩ := native_metadata ctx choose memory world prepared machine claim query parent progress executed
  have checked := (NativeGoldSingleZeroWire.begin_spec prepared.parent bound ctx.shape ctx.proof.zero info begun).2.1
  obtain ⟨degree,validated,count,rows⟩ := NativeGoldPackedChecks.first_checked ctx.shape ctx.proof.zero.first checked
  have sameDegree := Option.some.inj
    ((NativeGoldPackedZeroPreflight.metadata_spec ctx.shape info metadata).1.symm.trans validated)
  subst degree
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have complete : (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1.inner.control = .finished [claim] := by
    rw [←machineAt]; exact finished
  obtain ⟨tailInfo,tailMetadata,tailCount,tailWidths⟩ :=
    NativeGoldSingleTailGuards.guards prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] complete
  have sameInfo := Option.some.inj (metadata.symm.trans tailMetadata)
  subst tailInfo
  exact ⟨info,metadata,count,fun message member => (rows message member).1,tailCount,tailWidths⟩

theorem sent_degrees {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata ctx.shape = some info ∧
      ∃ (firstWidths : ∀ message ∈ ctx.proof.zero.first.val, message.val.length = info.degree+1)
        (tailWidths : ∀ message ∈ ctx.proof.zero.rest.val, message.val.length = info.tailDegree+1),
        (∀ message member, (NativeGoldBaseInterpolation.polynomial info.degree message.val (firstWidths message member)).natDegree ≤ info.degree) ∧
        ∀ message member, (NativeGoldBaseInterpolation.polynomial info.tailDegree message.val (tailWidths message member)).natDegree ≤ info.tailDegree := by
  obtain ⟨info,metadata,_,firstWidths,_,tailWidths⟩ := message_guards ctx choose memory world prepared machine claim query parent progress executed
  have actual := NativeGoldPackedZeroPreflight.metadata_spec ctx.shape info metadata
  refine ⟨info,metadata,firstWidths,tailWidths,?_,?_⟩
  · intro message member
    exact NativeGoldBaseInterpolation.polynomial_degree _ _ _
      (by have small := (NativeGoldPackedShape.validated_degree ctx.shape info.degree actual.1).2.1; omega)
  · intro message member
    exact NativeGoldBaseInterpolation.polynomial_degree _ _ _
      (by have small := (NativeGoldPackedShape.validated_degree info.reduced info.tailDegree actual.2.2.2).2.1; omega)

theorem degrees {Suffix Memory : Type} [Fintype Suffix] (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress))
    (tables : Fin ctx.shape.numFactors.val → Bool → Suffix → Fin ctx.shape.width.val → Goldilocks)
    (equality : Fin ctx.shape.width.val → Suffix → Goldilocks)
    (tailTables : (Fin ctx.shape.numFactors.val ⊕ Unit) → Bool → Suffix → Fin ctx.shape.width.val → Goldilocks) :
    ∃ (info : NativeGoldPackedZeroPreflight.Info) (admitted : NativeGoldPackedShape.Admitted ctx.shape),
      NativeGoldPackedZeroPreflight.metadata ctx.shape = some info ∧
      (∀ point, (PackedZeroFirst.polynomial (NativeGoldPackedPolynomialSchema.nodes ctx.shape admitted) (arity ctx.shape)
        (coefficient ctx.shape) (factorIndex ctx.shape admitted) tables equality point).natDegree ≤ info.degree) ∧
      (PackedSumcheckRound.polynomial (NativeGoldPackedPolynomialSchema.nodes ctx.shape admitted) (fun term => arity ctx.shape term+1)
        (coefficient ctx.shape) (PackedZeroFirst.reducedIndices (arity ctx.shape) (factorIndex ctx.shape admitted)) tailTables).natDegree ≤ info.tailDegree := by
  obtain ⟨_,info,_,metadata⟩ := native_metadata ctx choose memory world prepared machine claim query parent progress executed
  have schema := NativeGoldPackedPolynomialSchema.metadata_schema ctx.shape info metadata
  have actual := NativeGoldPackedZeroPreflight.metadata_spec ctx.shape info metadata
  refine ⟨info,schema.1,metadata,?_,?_⟩
  · intro point
    exact (NativeGoldPackedPolynomialSchema.first_degree ctx.shape schema.1 tables equality point).trans
      (le_of_eq schema.2.2.1.symm)
  · exact (NativeGoldPackedPolynomialSchema.tail_degree ctx.shape info.reduced schema.1 actual.2.2.1 tailTables).trans
      (le_of_eq schema.2.2.2.1.symm)

end FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract
