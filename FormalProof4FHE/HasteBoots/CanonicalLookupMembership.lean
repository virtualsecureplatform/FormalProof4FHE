module
public import FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic
public import FormalProof4FHE.HasteBoots.LookupValidatedPublicTable
public import FormalProof4FHE.HasteBoots.RebuiltJobPublicGeometry
public import FormalProof4FHE.HasteBoots.LookupReciprocalStatement
@[expose] public section

/-! Original tuple nonmembership on a complete canonical native job reduces
to its actual initial arithmetic failure, equality miss, compression miss or
reciprocal root. Native producer success and proof checks recover the literal
public total, nonzero offset and original raw multiplicities. No independent
heap, scalar acceptance interpretation or chosen count row is needed. -/
namespace FormalProof4FHE.HasteBoots.CanonicalLookupMembership
open scoped BigOperators
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeFields (Goldilocks)
open NativeExtensionFields (Goldilocks3)
open NativeFieldWire (goldExtensionValue)
open InputIndexedOracle (World)
open OracleProgram (Program)
noncomputable section
variable {Memory A : Type} {ctx : Context (Vector Opening)} {allocation : AllocatedFamilyFunctions.Allocation ctx}
    {program : Program A} {world : World}

def tuples (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) (dummy : NativeRootMessage.Digest) :=
  LookupTupleTest.tuples (data.origin.ready.jobs.get data.index).tag.request
    (NativeScalarQueryShape.checked_power _ _ _ data.job.view.shape) data.job.view.enough
    (CanonicalAllocatedJob.sources data dummy)

def table (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) :=
  LookupTupleTest.publicRows (data.origin.ready.jobs.get data.index).tag.request

def counts (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) :
    Fin (data.origin.ready.jobs.get data.index).tag.request.table.length → Goldilocks := fun row =>
  NativeFieldRepresentation.goldValue
    ((ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]?.getD [])[row.val]?.getD 0)

theorem counts_eq (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (values : Fin (data.origin.ready.jobs.get data.index).tag.request.table.length → NativeFieldRepresentation.GoldWord)
    (atValues : ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]? = some (List.ofFn values)) :
    counts data = fun row => NativeFieldRepresentation.goldValue (values row) := by
  funext row
  simp only [counts,atValues,Option.getD_some]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using row.isLt),Option.getD_some,List.getElem_ofFn]

def Passes (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) (dummy : NativeRootMessage.Digest) : Prop :=
  TupleLookupPair.Passes (tuples data dummy) (table data) (fun row => algebraMap Goldilocks Goldilocks3 (counts data row))
    (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y,
      goldExtensionValue (data.origin.ready.jobs.get data.index).output.r)

def Nonmember (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) (dummy : NativeRootMessage.Digest) : Prop :=
  ∃ position, ∀ row, tuples data dummy position ≠ table data row

def CompressionMiss (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) (dummy : NativeRootMessage.Digest) : Prop :=
  Nonmember data dummy ∧ ∀ position, ∃ row,
    TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (tuples data dummy position) =
      TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row)

def ReciprocalMiss (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) (dummy : NativeRootMessage.Digest) : Prop :=
  LookupReciprocalStatement.statement (data.origin.ready.jobs.get data.index).tag.request
    (NativeScalarQueryShape.checked_power _ _ _ data.job.view.shape) data.job.view.enough
    (CanonicalAllocatedJob.sources data dummy)
    (ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]?.getD [])
    (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y)
    (goldExtensionValue (data.origin.ready.jobs.get data.index).output.r)

/-- Successful request rebuilding supplies this public property at the
constructed boundary. The original job selects its own request and rows. -/
theorem rectangular (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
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
theorem nonpassing_covered (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (valid : NativeSharedLookupConfig.Valid (ctx.requests.val.map NativeLookupRequestWire.Request.toModel))
    (dummy : NativeRootMessage.Digest) (notPasses : ¬Passes data dummy) :
    CanonicalLookupArithmetic.FalsePair data dummy ∨ CanonicalLookupArithmetic.EqualityMiss data dummy := by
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
  exact CanonicalLookupArithmetic.nonpassing_covered data dummy (List.ofFn values) atValues
    (fun row => TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row))
    (fun row => algebraMap Goldilocks Goldilocks3 (counts data row)) domain.1 publicTotal notPasses

theorem reciprocal_miss (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (valid : NativeSharedLookupConfig.Valid (ctx.requests.val.map NativeLookupRequestWire.Request.toModel))
    (dummy : NativeRootMessage.Digest) (passed : Passes data dummy)
    (outside : ∃ position, ∀ row,
      TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (tuples data dummy position) ≠
        TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row)) :
    ReciprocalMiss data dummy := by
  have domain := LookupValidatedPublicTable.produced_domain _ (rectangular data valid) _ _ data.job.view.produced
  obtain ⟨helpers,checked,total⟩ := passed
  exact ⟨outside,ReciprocalPolynomial.helper_identity_implies_root _ _ _ helpers _ checked domain.2 total⟩

/-- All four original native failure branches remain explicit and refer to
this same job, complete public source/helper family and actual y/r values. -/
theorem nonmember_covered (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (valid : NativeSharedLookupConfig.Valid (ctx.requests.val.map NativeLookupRequestWire.Request.toModel))
    (dummy : NativeRootMessage.Digest) (bad : Nonmember data dummy) :
    CanonicalLookupArithmetic.FalsePair data dummy ∨ CanonicalLookupArithmetic.EqualityMiss data dummy ∨
      CompressionMiss data dummy ∨ ReciprocalMiss data dummy := by
  classical
  by_cases passed : Passes data dummy
  · by_cases matched : ∀ position, ∃ row,
        TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (tuples data dummy position) =
          TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row)
    · exact Or.inr (Or.inr (Or.inl ⟨bad,matched⟩))
    · have outside : ∃ position, ∀ row,
          TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (tuples data dummy position) ≠
            TupleHash.hash (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y) (table data row) := by
        simpa only [not_forall,not_exists] using matched
      exact Or.inr (Or.inr (Or.inr (reciprocal_miss data valid dummy passed outside)))
  · rcases nonpassing_covered data valid dummy passed with initial | equality
    · exact Or.inl initial
    · exact Or.inr (Or.inl equality)

end
end FormalProof4FHE.HasteBoots.CanonicalLookupMembership
