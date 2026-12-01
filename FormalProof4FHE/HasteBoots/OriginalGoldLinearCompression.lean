module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearFieldCheck
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues
@[expose] public section

/-! The original accepted radix linear check evaluates the trusted ordered
relations on the original received rows. A false original relation therefore
exposes an actual sampled-query compression miss or actual PCS coverage. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldRadixProgram (Context Reached linearContext)
open NativeGoldRadixLayout (Spec linearSource)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section
variable {Memory : Type} (bundle : Bundle) (stage : Stage) (ctx : Context) (world : World) (reached : Reached Memory)
    (layout : Spec ctx reached)

def received (factor : Fin (2*reached.bound.geometry.digits.val+2)) (lane : Fin (parameters bundle stage).width.val) : Goldilocks :=
  NativeGoldLinearFieldCheck.value ctx.proof.linear factor.val lane.val

def tables (dummy : Digest) (history : List Observation) (factor : Fin (2*reached.bound.geometry.digits.val+2)) :=
  ConstructedGoldNativeSource.logical bundle stage dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) (linearSource layout factor).root history
    (parameters bundle stage).numVariables.val

def Checked : Prop :=
  PackedLinear.check (DecompositionLinear.relations (d := reached.bound.geometry.digits.val) (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks))
    (received bundle stage ctx reached) = true

theorem checked (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.linear (parameters bundle stage)) :
    Checked bundle stage ctx reached := by
  have actual := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have facts := NativeGoldLinearProgram.initialized (linearContext ctx reached.assembly reached.relations) single memory world
    reached.linearWork reached.linear actual.2.2.2.1
  have bound := NativeGoldLinearWire.binding_origin (linearContext ctx reached.assembly reached.relations).parent reached.assembly.linear reached.relations
    world reached.linearWork.bound facts.binding
  have firstSame := roles reached.linearWork.bound.first (List.mem_of_head? bound.1)
  have accepted := facts.check
  rw [firstSame] at accepted
  have decoded := NativeGoldLinearFieldCheck.checked (parameters bundle stage).width reached.relations ctx.proof.linear accepted
  have native := NativeGoldRadixLayout.facts ctx single batch memory world reached result computed
  rw [native.2] at decoded
  apply (PackedLinear.check_iff _ _).mpr
  intro relation member
  have zero := decoded (relation.map (fun term => (term.1,term.2.val))) (List.mem_map.mpr ⟨relation,member,rfl⟩)
  rw [NativeGoldLinearFieldCheck.evaluate_indices] at zero
  exact zero

def Covered {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory) : Prop :=
  ∃ index, ∃ record : NativeGoldLinearReceipts.Record (linearContext ctx reached.assembly reached.relations) single world reached.linearWork reached.linear index,
    OriginalGoldLookupHelperValues.Covered bundle stage program world dummy
      (record.receipt.call.context ctx.runtime.tables ctx.runtime.fieldFuel record.receipt.before)

theorem truth_or_covered {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear) :
    (∀ factor, received bundle stage ctx reached factor = common.query.query.fold (tables bundle stage ctx world reached layout dummy (run program world).run.2 factor)) ∨
      Covered bundle stage ctx world reached program dummy single := by
  classical
  by_cases covered : Covered bundle stage ctx world reached program dummy single
  · exact Or.inr covered
  · left
    intro factor
    let index : Fin reached.assembly.linear.val.length := Fin.cast layout.linearCount.symm factor
    obtain ⟨record,outcome⟩ := common.rows index
    rcases outcome with correct | failed
    · have sourceEq : record.receipt.call.source = linearSource layout factor :=
        Option.some.inj (record.source.symm.trans (List.getElem?_eq_getElem index.isLt))
      have valueEq : received bundle stage ctx reached factor = ConstructedGoldNativeRowOpening.expected bundle stage
          (record.receipt.call.context ctx.runtime.tables ctx.runtime.fieldFuel record.receipt.before) := by
        funext lane
        exact NativeGoldLinearFieldCheck.value_row ctx.proof.linear index.val record.receipt.call.value record.value lane.val
      apply valueEq.trans
      simpa only [ConstructedGoldNativeRowOpening.source,NativeGoldRelationOpenings.Call.context,sourceEq,tables,linearContext] using correct
    · exact (covered ⟨index,record,failed⟩).elim

theorem passes {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear) (accepted : Checked bundle stage ctx reached) :
    PackedLinear.check (DecompositionLinear.relations (d := reached.bound.geometry.digits.val) (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks))
      (fun factor => common.query.query.fold (tables bundle stage ctx world reached layout dummy (run program world).run.2 factor)) = true ∨
    Covered bundle stage ctx world reached program dummy single := by
  rcases truth_or_covered bundle stage ctx world reached layout program dummy single common with truthful | covered
  · left
    rw [←funext truthful]
    exact accepted
  · exact Or.inr covered

def Miss {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear) : Prop :=
  ¬DecompositionLinear.Relation (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)
    (tables bundle stage ctx world reached layout dummy (run program world).run.2) ∧
  ∀ relation ∈ DecompositionLinear.relations (d := reached.bound.geometry.digits.val) (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks),
    common.query.query.fold (PackedLinear.residual relation (tables bundle stage ctx world reached layout dummy (run program world).run.2)) = 0

theorem relation_failure {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear) (accepted : Checked bundle stage ctx reached)
    (wrong : ¬DecompositionLinear.Relation (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)
      (tables bundle stage ctx world reached layout dummy (run program world).run.2)) :
    Miss bundle stage ctx world reached layout program dummy single common ∨ Covered bundle stage ctx world reached program dummy single := by
  rcases passes bundle stage ctx world reached layout program dummy single common accepted with passed | covered
  · left
    refine ⟨wrong,?_⟩
    intro relation member
    rw [PackedLinear.fold_residual]
    exact (PackedLinear.check_iff _ _).mp passed relation member
  · exact Or.inr covered

theorem miss_witness {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear)
    (miss : Miss bundle stage ctx world reached layout program dummy single common) :
    ∃ relation ∈ DecompositionLinear.relations (d := reached.bound.geometry.digits.val) (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks),
      PackedLinear.residual relation (tables bundle stage ctx world reached layout dummy (run program world).run.2) ≠ 0 ∧
      common.query.query.fold (PackedLinear.residual relation (tables bundle stage ctx world reached layout dummy (run program world).run.2)) = 0 := by
  classical
  have falseHolds : ¬PackedLinear.Holds (DecompositionLinear.relations (d := reached.bound.geometry.digits.val)
      (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)) (tables bundle stage ctx world reached layout dummy (run program world).run.2) :=
    fun holds => miss.1 ((DecompositionLinear.holds_iff _ _).mp holds)
  simp only [PackedLinear.Holds] at falseHolds
  push Not at falseHolds
  obtain ⟨relation,member,nonzero⟩ := falseHolds
  exact ⟨relation,member,nonzero,miss.2 relation member⟩

private theorem family_heq {d firstRows secondRows firstWidth secondWidth packing : ℕ}
    (rows : firstRows = secondRows) (width : firstWidth = secondWidth) (left : packing = firstWidth) (right : packing = secondWidth)
    (table : Fin (2*d+2) → (arity : ℕ) → MatrixFold.Cube arity → Fin packing → Goldilocks) :
    HEq (fun factor => fun cell : MatrixFold.Cube firstRows => fun lane : Fin firstWidth => table factor firstRows cell (Fin.cast left.symm lane))
      (fun factor => fun cell : MatrixFold.Cube secondRows => fun lane : Fin secondWidth => table factor secondRows cell (Fin.cast right.symm lane)) := by
  subst secondRows secondWidth
  rfl

theorem tables_heq {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin (NativeGoldRadixProgram.lookupContext ctx reached) world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (parameters bundle stage))
    (dummy : Digest) (history : List Observation) :
    HEq (OriginalGoldRadixSources.tables bundle stage ctx origin roles layout dummy history)
      (tables bundle stage ctx world reached layout dummy history) := by
  let slot : Fin reached.assembly.registry.val.length := ⟨0,by rw [layout.registryCount]; omega⟩
  have rows := OriginalGoldLookupFactors.source_rows bundle stage (NativeGoldRadixProgram.lookupContext ctx reached) origin roles slot
  have width := OriginalGoldLookupFactors.source_width bundle stage (NativeGoldRadixProgram.lookupContext ctx reached) origin roles slot
  unfold OriginalGoldRadixSources.tables tables
  exact family_heq rows.symm width.symm width rfl (fun factor arity => ConstructedGoldNativeSource.logical bundle stage dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) (linearSource layout factor).root history arity)

private theorem relation_reindex {d firstRows secondRows firstWidth secondWidth : ℕ}
    (rows : firstRows = secondRows) (width : firstWidth = secondWidth) (radix : Goldilocks)
    (left : Fin (2*d+2) → MatrixFold.Cube firstRows → Fin firstWidth → Goldilocks)
    (right : Fin (2*d+2) → MatrixFold.Cube secondRows → Fin secondWidth → Goldilocks) (same : HEq left right) :
    DecompositionLinear.Relation radix left ↔ DecompositionLinear.Relation radix right := by
  subst secondRows secondWidth
  cases same
  rfl

theorem relation_iff {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin (NativeGoldRadixProgram.lookupContext ctx reached) world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (parameters bundle stage))
    (dummy : Digest) (history : List Observation) :
    DecompositionLinear.Relation (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)
        (OriginalGoldRadixSources.tables bundle stage ctx origin roles layout dummy history) ↔
      DecompositionLinear.Relation (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)
        (tables bundle stage ctx world reached layout dummy history) := by
  let slot : Fin reached.assembly.registry.val.length := ⟨0,by rw [layout.registryCount]; omega⟩
  exact relation_reindex (OriginalGoldLookupFactors.source_rows bundle stage (NativeGoldRadixProgram.lookupContext ctx reached) origin roles slot).symm
    (OriginalGoldLookupFactors.source_width bundle stage (NativeGoldRadixProgram.lookupContext ctx reached) origin roles slot).symm _ _ _
    (tables_heq bundle stage ctx world reached layout origin roles dummy history)

theorem relation_failure_body {A : Type} (program : Program A) (dummy : Digest) (single : NativeGoldPcsProgram.Scheduler Memory)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear) (accepted : Checked bundle stage ctx reached)
    {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin (NativeGoldRadixProgram.lookupContext ctx reached) world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (parameters bundle stage))
    (wrong : ¬DecompositionLinear.Relation (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)
      (OriginalGoldRadixSources.tables bundle stage ctx origin roles layout dummy (run program world).run.2)) :
    Miss bundle stage ctx world reached layout program dummy single common ∨ Covered bundle stage ctx world reached program dummy single :=
  relation_failure bundle stage ctx world reached layout program dummy single common accepted
    (fun valid => wrong ((relation_iff bundle stage ctx world reached layout origin roles dummy (run program world).run.2).mpr valid))

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearCompression
