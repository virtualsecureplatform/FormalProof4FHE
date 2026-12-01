module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing
public import FormalProof4FHE.HasteBoots.LookupValidatedPublicTable
public import FormalProof4FHE.HasteBoots.RebuiltJobPublicGeometry
public import FormalProof4FHE.HasteBoots.LookupReciprocalStatement
@[expose] public section

/-! Nonmembership of an original active source tuple is covered by its
actual initial arithmetic failure, native equality miss, tuple compression
miss or reciprocal root. All sources and metadata are original factories;
public rectangularity and counts follow from native construction and proof checks. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership
open scoped BigOperators
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeFields (Goldilocks)
open NativeExtensionFields (Goldilocks3)
open NativeTranscript (Observation)
open NativeFieldWire (goldExtensionValue)
open OriginalGoldLookupFactors
open OracleProgram (run Program)
open InputIndexedOracle (World)
open OracleProgram (Program)
noncomputable section
variable {bundle : ClassicalGoldRoleBundle.Bundle} {sourceStage helperStage : ClassicalGoldRoleBundle.Stage}
    {helperRole : ClassicalGoldRoleBundle.roleIndex helperStage = 1 ∨ ClassicalGoldRoleBundle.roleIndex helperStage = 3}
    {ctx : Context (Vector Opening)} {world : World} {body : NativeSharedLookupBody.Bound}

def tuples (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body) (dummy : NativeRootMessage.Digest) (history : List Observation) :=
  LookupTupleTest.tuples (data.origin.ready.jobs.get data.index).tag.request
    (NativeScalarQueryShape.checked_power _ _ _ data.job.view.shape) data.job.view.enough
    (fun column => OriginalGoldLookupFactors.sourceAt bundle sourceStage ctx data.origin data.roles dummy history (data.job.slots.slot column))

def table (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body) :=
  LookupTupleTest.publicRows (data.origin.ready.jobs.get data.index).tag.request

def counts (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body) :
    Fin (data.origin.ready.jobs.get data.index).tag.request.table.length → Goldilocks := fun row =>
  NativeFieldRepresentation.goldValue
    ((ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]?.getD [])[row.val]?.getD 0)

theorem counts_eq (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body)
    (values : Fin (data.origin.ready.jobs.get data.index).tag.request.table.length → NativeFieldRepresentation.GoldWord)
    (atValues : ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]? = some (List.ofFn values)) :
    counts data = fun row => NativeFieldRepresentation.goldValue (values row) := by
  funext row
  simp only [counts,atValues,Option.getD_some]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using row.isLt),Option.getD_some,List.getElem_ofFn]

def Passes (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body) (dummy : NativeRootMessage.Digest) (history : List Observation) : Prop :=
  TupleLookupPair.Passes (tuples data dummy history) (table data) (fun row => algebraMap Goldilocks Goldilocks3 (counts data row))
    (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y,
      goldExtensionValue (data.origin.ready.jobs.get data.index).output.r)

def Nonmember (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body) (dummy : NativeRootMessage.Digest) (history : List Observation) : Prop :=
  ∃ position, ∀ row, tuples data dummy history position ≠ table data row

def CompressionMiss (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body) (dummy : NativeRootMessage.Digest) (history : List Observation) : Prop :=
  Nonmember data dummy history ∧ ∀ position, ∃ row,
    TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (tuples data dummy history position) =
      TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row)

def ReciprocalMiss (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body) (dummy : NativeRootMessage.Digest) (history : List Observation) : Prop :=
  LookupReciprocalStatement.statement (data.origin.ready.jobs.get data.index).tag.request
    (NativeScalarQueryShape.checked_power _ _ _ data.job.view.shape) data.job.view.enough
    (fun column => OriginalGoldLookupFactors.sourceAt bundle sourceStage ctx data.origin data.roles dummy history (data.job.slots.slot column))
    (ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]?.getD [])
    (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y)
    (goldExtensionValue (data.origin.ready.jobs.get data.index).output.r)

/-- Successful request rebuilding supplies this public property at the
constructed boundary. The original job selects its own request and rows. -/
theorem rectangular (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body)
    (valid : NativeSharedLookupConfig.Valid (ctx.requests.val.map NativeLookupRequestWire.Request.toModel)) :
    ∀ row ∈ (data.origin.ready.jobs.get data.index).tag.request.table,
      row.length = (data.origin.ready.jobs.get data.index).tag.request.columns := by
  have original := data.job.original
  rw [NativeSharedLookupParent.models_list] at original
  have spec := valid _ original
  intro row member
  rw [spec.2]
  exact spec.1.rectangular row member

/-- Completion recovers the count row and producer's literal public total;
failed semantic reciprocal checks then force the actual arithmetic/EQ split. -/
theorem nonpassing_covered (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body)
    (valid : NativeSharedLookupConfig.Valid (ctx.requests.val.map NativeLookupRequestWire.Request.toModel))
    (dummy : NativeRootMessage.Digest) (history : List Observation) (notPasses : ¬Passes data dummy history) :
    OriginalGoldLookupInitial.FalsePair data dummy history ∨ OriginalGoldLookupInitial.EqualityMiss data dummy history := by
  have rows := rectangular data valid
  obtain ⟨values,atValues⟩ := RebuiltJobPublicGeometry.counts_vector data.origin data.index
  have countValues := counts_eq data values atValues
  have total := LookupValidatedPublicTable.produced_total _ rows _ _ data.job.view.produced values
  have domain := LookupValidatedPublicTable.produced_domain _ rows _ _ data.job.view.produced
  have publicTotal : goldExtensionValue (NativeGoldExtensionArithmetic.tableSum
      (data.origin.ready.jobs.get data.index).output.inverses (List.ofFn values)) =
      ∑ row, algebraMap Goldilocks Goldilocks3 (counts data row) *
        (goldExtensionValue (data.origin.ready.jobs.get data.index).output.r +
          TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row))⁻¹ := by
    rw [countValues]
    exact total
  exact OriginalGoldLookupInitial.nonpassing_covered data dummy history (List.ofFn values) atValues
    (fun row => TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row))
    (fun row => algebraMap Goldilocks Goldilocks3 (counts data row)) domain.1 publicTotal notPasses

theorem reciprocal_miss (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body)
    (valid : NativeSharedLookupConfig.Valid (ctx.requests.val.map NativeLookupRequestWire.Request.toModel))
    (dummy : NativeRootMessage.Digest) (history : List Observation) (passed : Passes data dummy history)
    (outside : ∃ position, ∀ row,
      TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (tuples data dummy history position) ≠
        TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row)) :
    ReciprocalMiss data dummy history := by
  have domain := LookupValidatedPublicTable.produced_domain _ (rectangular data valid) _ _ data.job.view.produced
  obtain ⟨helpers,checked,total⟩ := passed
  exact ⟨outside,ReciprocalPolynomial.helper_identity_implies_root _ _ _ helpers _ checked domain.2 total⟩

/-- All four original native failure branches remain explicit and refer to
this same job, complete public source/helper family and actual y/r values. -/
theorem nonmember_covered (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body)
    (valid : NativeSharedLookupConfig.Valid (ctx.requests.val.map NativeLookupRequestWire.Request.toModel))
    (dummy : NativeRootMessage.Digest) (history : List Observation) (bad : Nonmember data dummy history) :
    OriginalGoldLookupInitial.FalsePair data dummy history ∨ OriginalGoldLookupInitial.EqualityMiss data dummy history ∨
      CompressionMiss data dummy history ∨ ReciprocalMiss data dummy history := by
  classical
  by_cases passed : Passes data dummy history
  · by_cases matched : ∀ position, ∃ row,
        TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (tuples data dummy history position) =
          TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row)
    · exact Or.inr (Or.inr (Or.inl ⟨bad,matched⟩))
    · have outside : ∃ position, ∀ row,
          TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (tuples data dummy history position) ≠
            TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row) := by
        simpa only [not_forall,not_exists] using matched
      exact Or.inr (Or.inr (Or.inr (reciprocal_miss data valid dummy history passed outside)))
  · rcases nonpassing_covered data valid dummy history passed with initial | equality
    · exact Or.inl initial
    · exact Or.inr (Or.inl equality)

def Healing (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world body)
    (dummy : NativeRootMessage.Digest) (history : List Observation) : Prop :=
  (∃ reader ∈ body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*data.index.val]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.sumInfo data.origin.geometry.geometry.1).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.sumInfo data.origin.geometry.geometry.1).maxMultiplicands.val message.evaluations.val width
          let correct := sumPolynomial bundle helperStage helperRole ctx data.origin data.sameHelper data.index dummy history reader
          sent.natDegree ≤ (LookupScalarGrammar.sumInfo data.origin.geometry.geometry.1).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.sumInfo data.origin.geometry.geometry.1).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) ∨
    (if (data.origin.ready.jobs.get data.index).tag.request.terminal.logicalLength.val = 2^data.origin.geometry.geometry.1.val then
      (∃ reader ∈ body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*data.index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo data.origin.geometry.geometry.1 (data.origin.ready.jobs.get data.index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo data.origin.geometry.geometry.1 (data.origin.ready.jobs.get data.index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := fullPolynomial bundle sourceStage helperStage helperRole ctx data.origin data.roles data.sameHelper data.index data.job dummy history reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo data.origin.geometry.geometry.1 (data.origin.ready.jobs.get data.index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo data.origin.geometry.geometry.1 (data.origin.ready.jobs.get data.index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)) else
      (∃ reader ∈ body.machine.completed,
      ∃ message : NativeScalarBatchWire.Message, reader.packet.messages.val[2*data.index.val+1]? = some message ∧
        ∃ width : message.evaluations.val.length = (LookupScalarGrammar.identityInfo data.origin.geometry.geometry.1 (data.origin.ready.jobs.get data.index).tag.request).maxMultiplicands.val+1,
          let sent := NativeGoldInterpolationPolynomial.polynomial (LookupScalarGrammar.identityInfo data.origin.geometry.geometry.1 (data.origin.ready.jobs.get data.index).tag.request).maxMultiplicands.val message.evaluations.val width
          let correct := partialPolynomial bundle sourceStage helperStage helperRole ctx data.origin data.roles data.sameHelper data.index data.job dummy history reader
          sent.natDegree ≤ (LookupScalarGrammar.identityInfo data.origin.geometry.geometry.1 (data.origin.ready.jobs.get data.index).tag.request).maxMultiplicands.val ∧ correct.natDegree ≤ (LookupScalarGrammar.identityInfo data.origin.geometry.geometry.1 (data.origin.ready.jobs.get data.index).tag.request).maxMultiplicands.val ∧
            sent ≠ correct ∧ sent.eval (goldExtensionValue reader.challenge) = correct.eval (goldExtensionValue reader.challenge)))

theorem false_pair_covered {A Memory : Type} (lookup : NativeGoldLookupVerification.Prepared Memory)
    (after : NativeDeferredBatchVerification.Progress Memory) (program : Program A)
    (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world lookup.body) (dummy : NativeRootMessage.Digest)
    (consequences : OriginalGoldLookupCoveredHealing.Consequences bundle sourceStage helperStage helperRole ctx world lookup after
      data.origin data.roles data.sameHelper data.index data.job dummy program)
    (initial : OriginalGoldLookupInitial.FalsePair data dummy (run program world).run.2) :
    Healing data dummy (run program world).run.2 ∨
      OriginalGoldLookupIdentityValues.Covered bundle sourceStage helperStage ctx world lookup after data.origin data.index data.job program dummy := by
  rcases initial with sum | identity
  · rcases consequences.1 sum with root | covered
    · exact Or.inl (Or.inl root)
    · exact Or.inr (Or.inr covered)
  · by_cases full : (data.origin.ready.jobs.get data.index).tag.request.terminal.logicalLength.val = 2^data.origin.geometry.geometry.1.val
    · have falseInitial := identity
      rw [OriginalGoldLookupInitial.identityTruth,ite_eq_left_iff.mpr (fun impossible => (impossible full).elim)] at falseInitial
      rcases consequences.2.2 full falseInitial with root | covered
      · left
        apply Or.inr
        rw [ite_eq_left_iff.mpr (fun impossible => (impossible full).elim)]
        exact root
      · exact Or.inr covered
    · have falseInitial := identity
      rw [OriginalGoldLookupInitial.identityTruth,ite_eq_right_iff.mpr (fun impossible => (full impossible).elim)] at falseInitial
      rcases consequences.2.1 full falseInitial with root | covered
      · left
        apply Or.inr
        rw [ite_eq_right_iff.mpr (fun impossible => (full impossible).elim)]
        exact root
      · exact Or.inr covered

theorem detected {A Memory : Type} (lookup : NativeGoldLookupVerification.Prepared Memory)
    (after : NativeDeferredBatchVerification.Progress Memory) (program : Program A)
    (data : OriginalGoldLookupInitial.Job bundle sourceStage helperStage helperRole ctx world lookup.body)
    (valid : NativeSharedLookupConfig.Valid (ctx.requests.val.map NativeLookupRequestWire.Request.toModel))
    (dummy : NativeRootMessage.Digest)
    (consequences : OriginalGoldLookupCoveredHealing.Consequences bundle sourceStage helperStage helperRole ctx world lookup after
      data.origin data.roles data.sameHelper data.index data.job dummy program)
    (bad : Nonmember data dummy (run program world).run.2) :
    Healing data dummy (run program world).run.2 ∨
      OriginalGoldLookupIdentityValues.Covered bundle sourceStage helperStage ctx world lookup after data.origin data.index data.job program dummy ∨
      OriginalGoldLookupInitial.EqualityMiss data dummy (run program world).run.2 ∨
      CompressionMiss data dummy (run program world).run.2 ∨ ReciprocalMiss data dummy (run program world).run.2 := by
  rcases nonmember_covered data valid dummy (run program world).run.2 bad with initial | equality | compression | reciprocal
  · rcases false_pair_covered lookup after program data dummy consequences initial with root | covered
    · exact Or.inl root
    · exact Or.inr (Or.inl covered)
  · exact Or.inr (Or.inr (Or.inl equality))
  · exact Or.inr (Or.inr (Or.inr (Or.inl compression)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr reciprocal)))

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership
