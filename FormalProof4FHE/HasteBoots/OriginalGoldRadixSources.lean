module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixLayout
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership
@[expose] public section

/-! The full radix table factory reads the original linear registry's raw
roots. Removing its input yields the same factors used by every original
lookup job, at the literal digit and borrow addresses. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldRadixSources
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldRadixProgram (Context Reached lookupContext)
open NativeGoldRadixLayout (Spec linearSource comparisonSource)
open NativeGoldRadixComparisonOrigin (Record)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeFields (Goldilocks)
open InputIndexedOracle (World)
open MatrixFold (Cube)
noncomputable section
variable {Memory : Type} (bundle : Bundle) (stage : Stage) (ctx : Context)
    {world : World} {reached : Reached Memory} {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin (lookupContext ctx reached) world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (parameters bundle stage))
    (spec : Spec ctx reached)

def tables (dummy : Digest) (history : List Observation)
    (factor : Fin (2*reached.bound.geometry.digits.val+2)) : Cube body.sourceVariables → Fin (3+origin.padding) → Goldilocks :=
  fun cell lane => ConstructedGoldNativeSource.logical bundle stage dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage)))
    (linearSource spec factor).root history body.sourceVariables cell
    (Fin.cast (OriginalGoldLookupFactors.source_width bundle stage (lookupContext ctx reached) origin roles ⟨0,by change 0 < reached.assembly.registry.val.length; rw [spec.registryCount]; omega⟩).symm lane)

theorem comparison_tables (dummy : Digest) (history : List Observation)
    (factor : Fin (2*reached.bound.geometry.digits.val+1)) :
    RadixLookupSources.comparisonRegistry (tables bundle stage ctx origin roles spec dummy history) factor =
      OriginalGoldLookupFactors.sourceAt bundle stage (lookupContext ctx reached) origin roles dummy history
        (Fin.cast spec.registryCount.symm factor) := by
  unfold RadixLookupSources.comparisonRegistry tables OriginalGoldLookupFactors.sourceAt
  rw [←NativeGoldRadixLayout.comparison_source spec factor]
  rfl

theorem columns {index : Fin origin.ready.jobs.length} (record : Record ctx world reached body origin index) :
    (origin.ready.jobs.get index).tag.request.columns = 3 := by
  rw [record.model]
  exact record.spec.columns

theorem slots {index : Fin origin.ready.jobs.length} (record : Record ctx world reached body origin index)
    (job : LookupExecutionJob.Job origin index) (column : Fin 3) :
    job.slots.slot (Fin.cast (columns ctx origin record).symm column) =
      Fin.cast spec.registryCount.symm (RadixLookupSources.comparisonSlots record.limb column) := by
  apply Fin.ext
  have ordered : List.ofFn (fun i => (job.slots.slot i).val) =
      [record.limb.val,reached.bound.geometry.digits.val+record.limb.val,reached.bound.geometry.digits.val+record.limb.val+1] := by
    rw [job.slots.ordered,record.model]
    exact record.spec.slots
  have selected := congrArg (fun entries : List ℕ => entries[(Fin.cast (columns ctx origin record).symm column).val]?) ordered
  simp only [List.getElem?_ofFn,dite_eq_left (Fin.cast (columns ctx origin record).symm column).isLt] at selected
  change some (job.slots.slot (Fin.cast (columns ctx origin record).symm column)).val =
    [record.limb.val,reached.bound.geometry.digits.val+record.limb.val,reached.bound.geometry.digits.val+record.limb.val+1][column.val]? at selected
  change (job.slots.slot (Fin.cast (columns ctx origin record).symm column)).val =
    (RadixLookupSources.comparisonSlots record.limb column).val
  fin_cases column <;> apply Option.some.inj <;> exact selected

theorem tuple_sources {index : Fin origin.ready.jobs.length} (record : Record ctx world reached body origin index)
    (job : LookupExecutionJob.Job origin index) (dummy : Digest) (history : List Observation)
    (cell : Cube body.sourceVariables) (lane : Fin (3+origin.padding)) :
    (fun column => OriginalGoldLookupFactors.sourceAt bundle stage (lookupContext ctx reached) origin roles dummy history
      (job.slots.slot (Fin.cast (columns ctx origin record).symm column)) cell lane) =
      RadixLookupSources.tuple (tables bundle stage ctx origin roles spec dummy history) record.limb cell lane := by
  rw [←RadixLookupSources.tuple_comparisonRegistry]
  funext column
  rw [comparison_tables,slots ctx origin spec record job column]
  rfl

private theorem public_member_of_model (config : NativeGoldRadixBinding.Config) (digits : NativeUsizeMessage.Usize)
    (limb : Fin digits.val) (raw : NativeLookupRequestWire.Request)
    (checked : NativeGoldRadixComparison.Spec config digits limb raw)
    (actual : NativeSharedLookupStatement.Request) (same : actual = raw.toModel)
    (columns : actual.columns = 3) (row : Fin actual.table.length) :
    (fun column => LookupTupleTest.publicRows actual row (Fin.cast columns.symm column)) ∈
      RadixCanonicity.table NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix config.bits)
        (RadixCanonicity.modulusDigit NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix config.bits) limb.val) := by
  subst actual
  apply (NativeGoldRadixComparison.membership checked _).mpr
  refine ⟨⟨row.val,?_⟩,?_⟩
  · simpa only [NativeLookupRequestWire.Request.toModel,NativeLookupRequestWire.Table.values,List.length_map] using row.isLt
  · rfl

theorem public_member {index : Fin origin.ready.jobs.length} (record : Record ctx world reached body origin index)
    (row : Fin (origin.ready.jobs.get index).tag.request.table.length) :
    (fun column => LookupTupleTest.publicRows (origin.ready.jobs.get index).tag.request row
      (Fin.cast (columns ctx origin record).symm column)) ∈
      RadixCanonicity.table NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix ctx.input.config.bits)
        (RadixCanonicity.modulusDigit NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix ctx.input.config.bits) record.limb.val) :=
  public_member_of_model _ _ _ _ record.spec _ record.model (columns ctx origin record) row

private theorem active_tuple {padding rows : ℕ} (request : NativeSharedLookupStatement.Request)
    (shape : 3+padding = 2^NativeScalarQueryShape.laneBits (3+padding))
    (enough : request.terminal.logicalLength.val ≤ 2^(NativeScalarQueryShape.laneBits (3+padding)+rows))
    (sources : Fin request.columns → Cube rows → Fin (3+padding) → Goldilocks)
    (cell : Cube rows) (lane : Fin (3+padding))
    (active : lane.val+(3+padding)*(FlatMatrixFold.index rows cell).val < request.terminal.logicalLength.val) :
    ∃ position, LookupTupleTest.tuples request shape enough sources position = fun column => sources column cell lane := by
  let scalar := LookupSourceFlattening.split.symm (ExtensionQuery.nativeLanes shape lane,cell)
  have address : (FlatMatrixFold.index _ scalar).val = lane.val+(3+padding)*(FlatMatrixFold.index rows cell).val := by
    simpa only [scalar,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using LookupSourceFlattening.flatten_address shape scalar
  let position : Fin request.terminal.logicalLength.val := ⟨(FlatMatrixFold.index _ scalar).val,by rw [address]; exact active⟩
  have recovered : LookupReciprocalEnforcement.cells (Nat.add_sub_of_le enough)
      (position.castAdd (2^(NativeScalarQueryShape.laneBits (3+padding)+rows)-request.terminal.logicalLength.val)) = scalar := by
    apply (FlatMatrixFold.index _).injective
    apply Fin.ext
    rw [LookupReciprocalEnforcement.cells_address]
    rfl
  refine ⟨position,?_⟩
  funext column
  change LookupSourceFlattening.flatten shape (sources column) (LookupReciprocalEnforcement.cells _ _) = _
  rw [recovered]
  exact LookupSourceFlattening.flatten_recover shape (sources column) cell lane

-- A bad active comparison is the existing original-job nonmembership event;
-- no new tuple family or received source table is introduced.
theorem nonmember {helperStage : Stage}
    {helper : ClassicalGoldRoleBundle.roleIndex helperStage = 1 ∨ ClassicalGoldRoleBundle.roleIndex helperStage = 3}
    (data : OriginalGoldLookupInitial.Job bundle stage helperStage helper (lookupContext ctx reached) world body)
    (layout : Spec ctx reached)
    (record : Record ctx world reached body data.origin data.index)
    (dummy : Digest) (history : List Observation) (cell : Cube body.sourceVariables) (lane : Fin (3+data.origin.padding))
    (active : lane.val+(3+data.origin.padding)*(FlatMatrixFold.index body.sourceVariables cell).val < ctx.input.config.logicalLength.val)
    (outside : RadixLookupSources.tuple (tables bundle stage ctx data.origin data.roles layout dummy history) record.limb cell lane ∉
      RadixCanonicity.table NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix ctx.input.config.bits)
        (RadixCanonicity.modulusDigit NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix ctx.input.config.bits) record.limb.val)) :
    OriginalGoldLookupMembership.Nonmember data dummy history := by
  have logical : (data.origin.ready.jobs.get data.index).tag.request.terminal.logicalLength = ctx.input.config.logicalLength := by
    rw [record.model]
    exact record.spec.logical
  obtain ⟨position,atPosition⟩ := active_tuple _ (NativeScalarQueryShape.checked_power _ _ _ data.job.view.shape) data.job.view.enough
    (fun column => OriginalGoldLookupFactors.sourceAt bundle stage (lookupContext ctx reached) data.origin data.roles dummy history
      (data.job.slots.slot column)) cell lane (by rw [logical]; exact active)
  refine ⟨position,?_⟩
  intro row equal
  apply outside
  have triple := tuple_sources bundle stage ctx data.origin data.roles layout record data.job dummy history cell lane
  rw [←triple]
  have atRow : (fun column => OriginalGoldLookupFactors.sourceAt bundle stage (lookupContext ctx reached) data.origin data.roles dummy history
      (data.job.slots.slot column) cell lane) = LookupTupleTest.publicRows (data.origin.ready.jobs.get data.index).tag.request row :=
    atPosition.symm.trans equal
  have tripleEq : (fun column => OriginalGoldLookupFactors.sourceAt bundle stage (lookupContext ctx reached) data.origin data.roles dummy history
      (data.job.slots.slot (Fin.cast (columns ctx data.origin record).symm column)) cell lane) =
      (fun column => LookupTupleTest.publicRows (data.origin.ready.jobs.get data.index).tag.request row
        (Fin.cast (columns ctx data.origin record).symm column)) := by
    funext column
    exact congrFun atRow _
  rw [tripleEq]
  exact public_member ctx data.origin record row

theorem comparison_failure {helperStage : Stage}
    (helper : ClassicalGoldRoleBundle.roleIndex helperStage = 1 ∨ ClassicalGoldRoleBundle.roleIndex helperStage = 3)
    (sameHelper : (lookupContext ctx reached).helper = parameters bundle helperStage)
    (covered : NativeGoldRadixComparisonOrigin.Covered ctx world reached body)
    (dummy : Digest) (history : List Observation) (cell : Cube body.sourceVariables) (lane : Fin (3+origin.padding))
    (active : lane.val+(3+origin.padding)*(FlatMatrixFold.index body.sourceVariables cell).val < ctx.input.config.logicalLength.val)
    (outside : ∃ limb, RadixLookupSources.tuple (tables bundle stage ctx origin roles spec dummy history) limb cell lane ∉
      RadixCanonicity.table NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix ctx.input.config.bits)
        (RadixCanonicity.modulusDigit NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix ctx.input.config.bits) limb.val)) :
    ∃ index, ∃ job : LookupExecutionJob.Job origin index,
      (origin.ready.jobs.get index).tag.repetition = 0 ∧
      OriginalGoldLookupMembership.Nonmember
        (⟨origin,roles,sameHelper,index,job⟩ : OriginalGoldLookupInitial.Job bundle stage helperStage helper (lookupContext ctx reached) world body) dummy history := by
  obtain ⟨limb,bad⟩ := outside
  obtain ⟨index,record,same,repetition⟩ := (covered origin).2 limb
  obtain ⟨job⟩ := LookupExecutionJob.recover origin index
  refine ⟨index,job,repetition,?_⟩
  exact nonmember bundle stage ctx ⟨origin,roles,sameHelper,index,job⟩ spec record dummy history cell lane active (by simpa only [same] using bad)

theorem canonical_failure {helperStage : Stage}
    (helper : ClassicalGoldRoleBundle.roleIndex helperStage = 1 ∨ ClassicalGoldRoleBundle.roleIndex helperStage = 3)
    (sameHelper : (lookupContext ctx reached).helper = parameters bundle helperStage)
    (covered : NativeGoldRadixComparisonOrigin.Covered ctx world reached body)
    (dummy : Digest) (history : List Observation) (cell : Cube body.sourceVariables) (lane : Fin (3+origin.padding))
    (active : lane.val+(3+origin.padding)*(FlatMatrixFold.index body.sourceVariables cell).val < ctx.input.config.logicalLength.val)
    (wrong : ¬RadixCanonicity.CanonicalAt NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix ctx.input.config.bits)
      (tables bundle stage ctx origin roles spec dummy history) cell lane) :
    ¬DecompositionLinear.Relation (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)
      (tables bundle stage ctx origin roles spec dummy history) ∨
    ∃ index, ∃ job : LookupExecutionJob.Job origin index,
      (origin.ready.jobs.get index).tag.repetition = 0 ∧
      OriginalGoldLookupMembership.Nonmember
        (⟨origin,roles,sameHelper,index,job⟩ : OriginalGoldLookupInitial.Job bundle stage helperStage helper (lookupContext ctx reached) world body) dummy history := by
  have bounds := NativeGoldRadixComparison.count_enough ctx.input.config reached.bound.geometry.digits spec.counted
  rcases RadixCanonicity.failure_dichotomy bounds.1 bounds.2.1 bounds.2.2 _ cell lane wrong with failed | outside
  · exact Or.inl failed
  · exact Or.inr (comparison_failure bundle stage ctx origin roles spec helper sameHelper covered dummy history cell lane active outside)

theorem digit_failure {helperStage : Stage}
    (helper : ClassicalGoldRoleBundle.roleIndex helperStage = 1 ∨ ClassicalGoldRoleBundle.roleIndex helperStage = 3)
    (sameHelper : (lookupContext ctx reached).helper = parameters bundle helperStage)
    (covered : NativeGoldRadixComparisonOrigin.Covered ctx world reached body)
    (dummy : Digest) (history : List Observation) (cell : Cube body.sourceVariables) (lane : Fin (3+origin.padding))
    (active : lane.val+(3+origin.padding)*(FlatMatrixFold.index body.sourceVariables cell).val < ctx.input.config.logicalLength.val)
    (digit : Fin reached.bound.geometry.digits.val)
    (wrong : (tables bundle stage ctx origin roles spec dummy history (DecompositionLinear.digit digit) cell lane).val ≠
      (tables bundle stage ctx origin roles spec dummy history DecompositionLinear.input cell lane).val /
        (NativeGoldPbsDigits.radix ctx.input.config.bits)^digit.val % NativeGoldPbsDigits.radix ctx.input.config.bits) :
    ¬DecompositionLinear.Relation (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)
      (tables bundle stage ctx origin roles spec dummy history) ∨
    ∃ index, ∃ job : LookupExecutionJob.Job origin index,
      (origin.ready.jobs.get index).tag.repetition = 0 ∧
      OriginalGoldLookupMembership.Nonmember
        (⟨origin,roles,sameHelper,index,job⟩ : OriginalGoldLookupInitial.Job bundle stage helperStage helper (lookupContext ctx reached) world body) dummy history := by
  classical
  by_cases linear : DecompositionLinear.Relation (NativeGoldPbsDigits.radix ctx.input.config.bits : Goldilocks)
      (tables bundle stage ctx origin roles spec dummy history)
  · have bounds := NativeGoldRadixComparison.count_enough ctx.input.config reached.bound.geometry.digits spec.counted
    have missing : ¬RadixCanonicity.LookupAt NativeFields.goldilocksModulus (NativeGoldPbsDigits.radix ctx.input.config.bits)
        (tables bundle stage ctx origin roles spec dummy history) cell lane :=
      fun checked => wrong (RadixCanonicity.digits_of_constraints bounds.1 bounds.2.1 bounds.2.2 _ linear cell lane checked digit)
    exact Or.inr (comparison_failure bundle stage ctx origin roles spec helper sameHelper covered dummy history cell lane active (not_forall.mp missing))
  · exact Or.inl linear

end
end FormalProof4FHE.HasteBoots.OriginalGoldRadixSources
