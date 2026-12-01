module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors
public import FormalProof4FHE.HasteBoots.LookupReciprocalEnforcement
@[expose] public section

/-! Literal original native claims equal the public helper sum and original
EQ-weighted masked residual. A nonzero Boolean residual missed by the actual
EQ draw remains explicit; it is never treated as pointwise validity. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial
open scoped BigOperators
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeFields (Goldilocks)
open NativeExtensionFields (Goldilocks3 goldilocksBasis)
open NativeFieldWire (goldExtensionValue)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open MatrixFold (Cube)
noncomputable section

structure Job (bundle : ClassicalGoldRoleBundle.Bundle) (sourceStage helperStage : ClassicalGoldRoleBundle.Stage)
    (helperRole : ClassicalGoldRoleBundle.roleIndex helperStage = 1 ∨ ClassicalGoldRoleBundle.roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) (world : World) (body : NativeSharedLookupBody.Bound) where
  origin : AllocatedLookupIdentity.NativeOrigin ctx world body
  roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (ClassicalGoldRoleBundle.parameters bundle sourceStage)
  sameHelper : ctx.helper = ClassicalGoldRoleBundle.parameters bundle helperStage
  index : Fin origin.ready.jobs.length
  job : LookupExecutionJob.Job origin index

variable {bundle : ClassicalGoldRoleBundle.Bundle} {sourceStage helperStage : ClassicalGoldRoleBundle.Stage}
    {helperRole : ClassicalGoldRoleBundle.roleIndex helperStage = 1 ∨ ClassicalGoldRoleBundle.roleIndex helperStage = 3}
    {ctx : Context (Vector Opening)} {world : World} {body : NativeSharedLookupBody.Bound}

abbrev dimension (data : Job bundle sourceStage helperStage helperRole ctx world body) :=
  NativeScalarQueryShape.laneBits (3+data.origin.padding)+body.sourceVariables

def helper (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) :=
  OriginalGoldLookupFactors.helperScalar bundle helperStage helperRole ctx data.origin data.sameHelper data.index dummy history

def source (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) :=
  ExtensionLookupIdentity.hashTable (goldExtensionValue (data.origin.ready.jobs.get data.index).output.y)
    (fun column => LookupSourceFlattening.flatten (NativeScalarQueryShape.checked_power _ _ _ data.job.view.shape)
      (OriginalGoldLookupFactors.sourceAt bundle sourceStage ctx data.origin data.roles dummy history (data.job.slots.slot column)))

def residual (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) :
    Cube (dimension data) → Goldilocks3 := fun cell =>
  ReciprocalMask.residual (goldExtensionValue (data.origin.ready.jobs.get data.index).output.r)
    (source data dummy history cell) (helper data dummy history cell)
    (decide ((FlatMatrixFold.index (dimension data) cell).val <
      (data.origin.ready.jobs.get data.index).tag.request.terminal.logicalLength.val))

def weighted (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) : Goldilocks3 :=
  ∑ cell, PackedEqualityCube.weight (fun i => goldExtensionValue (data.job.view.eqPoint i)) cell * residual data dummy history cell

def EqualityMiss (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) : Prop :=
  (∃ cell, residual data dummy history cell ≠ 0) ∧ weighted data dummy history = 0

def sumTruth (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) : Goldilocks3 :=
  ScalarNativeSourceHealing.truth ScalarLookupExpression.sumArity ScalarLookupExpression.sumCoefficient ScalarLookupExpression.sumIndices
    (dimension data) (fun _ => helper data dummy history) []

def identityTruth (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) : Goldilocks3 :=
  if (data.origin.ready.jobs.get data.index).tag.request.terminal.logicalLength.val = 2^data.origin.geometry.geometry.1.val then
    ScalarNativeSourceHealing.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
      (dimension data) (OriginalGoldLookupFactors.fullFactors bundle sourceStage helperStage helperRole ctx data.origin data.roles data.sameHelper data.index data.job dummy history) []
  else ScalarNativeSourceHealing.truth ExtensionLookupIdentity.partialArity (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (data.origin.ready.jobs.get data.index).output.r)) ExtensionLookupIdentity.partialIndices
      (dimension data) (OriginalGoldLookupFactors.partialFactors bundle sourceStage helperStage helperRole ctx data.origin data.roles data.sameHelper data.index data.job dummy history) []

theorem sum_truth (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) :
    sumTruth data dummy history = ∑ cell, helper data dummy history cell := by
  exact ScalarLookupExpression.sum_initial (helper data dummy history)

theorem identity_truth (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) :
    identityTruth data dummy history = weighted data dummy history := by
  unfold identityTruth
  split_ifs with full
  · have dimensionEq := data.job.view.dimension
    have fullDimension : (data.origin.ready.jobs.get data.index).tag.request.terminal.logicalLength.val = 2^(dimension data) := by
      rw [full,dimensionEq]
    change ScalarSourcePolynomial.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient
      ExtensionLookupIdentity.fullIndices (dimension data) []
      (OriginalGoldLookupFactors.fullFactors bundle sourceStage helperStage helperRole ctx data.origin data.roles data.sameHelper data.index data.job dummy history) = _
    unfold OriginalGoldLookupFactors.fullFactors LookupIdentityCausalReduction.fullTables
    rw [ScalarLookupExpression.full_initial]
    unfold weighted residual source helper
    rw [fullDimension]
    rfl

  · exact ScalarLookupExpression.partial_initial _ _ _ _ _ _

/-- Recover both literal initial claims and their request-indexed counts from
successful native preparation. Repetitions retain their original job index. -/
theorem claims (data : Job bundle sourceStage helperStage helperRole ctx world body) :
    ∃ counts, ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]? = some counts ∧
      ScalarChainHealing.value (2*data.index.val) data.origin.ready.statement.claims.val =
        some (goldExtensionValue (NativeGoldExtensionArithmetic.tableSum (data.origin.ready.jobs.get data.index).output.inverses counts)) ∧
      ScalarChainHealing.value (2*data.index.val+1) data.origin.ready.statement.claims.val = some 0 := by
  obtain ⟨_,_,counts,atCounts,even,odd⟩ := LookupScalarGrammar.protocol_pair ctx.requests.property.le
    (NativeSharedLookupParent.models ctx.requests) data.origin.geometry.geometry.1 ctx.proof.values.multiplicities
    ctx.proof.values.roots ctx.proof.roots.property 7 ctx.lookupFuel ctx.equalityFuel _ world data.origin.ready
    data.origin.prepared data.index.val data.index.isLt
  refine ⟨counts,atCounts,?_,?_⟩
  · simp only [ScalarChainHealing.value,even,Option.map_some]
    rfl
  · simp only [ScalarChainHealing.value,odd,Option.map_some,NativeGoldLookup.zero_value]

def FalsePair (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation) : Prop :=
  (ScalarChainHealing.value (2*data.index.val) data.origin.ready.statement.claims.val ≠ some (sumTruth data dummy history)) ∨
    (ScalarChainHealing.value (2*data.index.val+1) data.origin.ready.statement.claims.val ≠ some (identityTruth data dummy history))

/-- Exact characterization uses the original public sum and actual EQ point.
It does not replace pointwise validity with a vanishing weighted sum. -/
theorem false_pair_iff (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation)
    (counts : List NativeFieldRepresentation.GoldWord)
    (atCounts : ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]? = some counts) :
    FalsePair data dummy history ↔
      (∑ cell, helper data dummy history cell) ≠ goldExtensionValue (NativeGoldExtensionArithmetic.tableSum
        (data.origin.ready.jobs.get data.index).output.inverses counts) ∨ weighted data dummy history ≠ 0 := by
  obtain ⟨actual,atActual,even,odd⟩ := claims data
  have same : actual = counts := Option.some.inj (atActual.symm.trans atCounts)
  subst actual
  rw [FalsePair,even,odd,sum_truth,identity_truth]
  simp only [ne_eq,Option.some.injEq]
  constructor <;> intro h <;> rcases h with h | h
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Ne.symm h)
  · exact Or.inl (Ne.symm h)
  · exact Or.inr (Ne.symm h)

/-- A concrete bad reciprocal relation is covered by an originally false
scalar equation or a nonzero residual missed by the original equality draw. -/
theorem obstruction (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation)
    (counts : List NativeFieldRepresentation.GoldWord)
    (atCounts : ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]? = some counts)
    (broken : (∑ cell, helper data dummy history cell) ≠ goldExtensionValue (NativeGoldExtensionArithmetic.tableSum
      (data.origin.ready.jobs.get data.index).output.inverses counts) ∨ ∃ cell, residual data dummy history cell ≠ 0) :
    FalsePair data dummy history ∨ EqualityMiss data dummy history := by
  by_cases nonzero : weighted data dummy history ≠ 0
  · exact Or.inl ((false_pair_iff data dummy history counts atCounts).mpr (Or.inr nonzero))
  · rcases broken with badSum | badCell
    · exact Or.inl ((false_pair_iff data dummy history counts atCounts).mpr (Or.inl badSum))
    · exact Or.inr ⟨badCell,not_not.mp nonzero⟩

/-- Reciprocal nonpassing implies the concrete native obstruction once the
original producer's public total is identified. The total and nonzero-r links
remain explicit obligations; neither is inferred from scalar acceptance. -/
theorem nonpassing_covered {size : ℕ}
    (data : Job bundle sourceStage helperStage helperRole ctx world body) (dummy : Digest) (history : List Observation)
    (counts : List NativeFieldRepresentation.GoldWord)
    (atCounts : ctx.proof.values.multiplicities[(data.origin.ready.jobs.get data.index).tag.ordinal.val]? = some counts)
    (table multiplicities : Fin size → Goldilocks3)
    (rNonzero : goldExtensionValue (data.origin.ready.jobs.get data.index).output.r ≠ 0)
    (publicTotal : goldExtensionValue (NativeGoldExtensionArithmetic.tableSum
      (data.origin.ready.jobs.get data.index).output.inverses counts) =
        ∑ i, multiplicities i * (goldExtensionValue (data.origin.ready.jobs.get data.index).output.r + table i)⁻¹)
    (notPasses : ¬ReciprocalDetection.Passes
      (LookupReciprocalEnforcement.activeSource
        (Nat.add_sub_of_le data.job.view.enough) (source data dummy history)) table multiplicities
      (goldExtensionValue (data.origin.ready.jobs.get data.index).output.r)) :
    FalsePair data dummy history ∨ EqualityMiss data dummy history := by
  apply obstruction data dummy history counts atCounts
  have bad := LookupReciprocalEnforcement.not_passes_obstruction
    (Nat.add_sub_of_le data.job.view.enough)
    (goldExtensionValue (data.origin.ready.jobs.get data.index).output.r)
    (source data dummy history) (helper data dummy history) table multiplicities rNonzero notPasses
  rw [← publicTotal] at bad
  exact bad

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial
