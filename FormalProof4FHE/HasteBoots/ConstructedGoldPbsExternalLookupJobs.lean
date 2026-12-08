module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalLookupDegree
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldClassicalStandardEntry (Context program original)
open ConstructedGoldClassicalKeySwitchEntry (nativeContext Prefix)
open ConstructedGoldNativeLookupChallengeWork (RebuiltCaller)
open NativeGoldBatchOpening (Opening)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

/-- The size of a radix lookup job is fixed by its native request constructor. -/
theorem radix_job_shape (config : NativeGoldRadixBinding.Config) (requests : Vector NativeLookupRequestWire.Request)
    (built : NativeGoldRadixConstruction.requests config = some requests) (req : NativeSharedLookupStatement.Request)
    (member : req ∈ requests.val.map NativeLookupRequestWire.Request.toModel) :
    req.table.length = 2*NativeGoldPbsDigits.radix config.bits ∧ req.columns = 3 ∧ req.terminal.logicalLength = config.logicalLength := by
  obtain ⟨r,at_r,rfl⟩ := List.mem_map.mp member
  obtain ⟨digits,counted,_,ordered⟩ := NativeGoldRadixConstruction.requests_spec config requests built
  obtain ⟨j,inside,at_j⟩ := NativeGoldPackedZeroDimensions.related_right ordered r at_r
  have spec := NativeGoldRadixComparison.request config digits counted ⟨j,List.mem_range.mp inside⟩ r at_j
  refine ⟨?_,spec.columns,spec.logical⟩
  have sizes := congrArg List.length spec.rows
  simpa [NativeLookupRequestWire.Request.toModel,NativeLookupRequestWire.Table.values,RadixCanonicity.table,List.length_flatMap,Nat.mul_comm] using sizes

/-- Exact parameters of a job issued by the final key-switch radix verifier. -/
theorem switching_job_shape {M : Type} (c : Context M) (mem : M) (w : World) (prior : Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress M)
    (verified : (run (program c mem) w).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (req : NativeSharedLookupStatement.Request) (member : req ∈ reached.radix.requests.val.map NativeLookupRequestWire.Request.toModel) :
    req.table.length = 64 ∧ req.columns = 3 ∧ req.terminal.logicalLength.val = 2048 := by
  have ks := ConstructedGoldClassicalKeySwitchEntry.program_origin (original c) mem w prior _ verified
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original c) prior) c.single c.batch
    prior.progress.memory w reached _ ks.2
  have radix := NativeGoldRadixProgram.program_origin reached.context c.single c.batch reached.product.progress.memory w
    reached.radix reached.lookup native.radix
  obtain ⟨rows,cols,len⟩ := radix_job_shape reached.context.input.config _ radix.2.2.2.2.1 req member
  have bits := (ConstructedGoldClassicalLinearStoppingBound.canonical c mem w prior reached work progress verified).2
  rw [bits] at rows
  refine ⟨rows,cols,?_⟩
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext (original c) prior) reached.product reached.context native.context
  have dims := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions (original c) mem w prior reached work progress verified
  obtain ⟨checked,checkedAt,same⟩ := Option.map_eq_some_iff.mp context.1
  rw [len,←same]
  change checked.val = 2*1024
  rw [←dims.1]
  exact NativeGoldPbsValidation.checked_spec _ _ checkedAt

/-- Outside bad seed order, a nonmember reaches the paired initial claims,
lookup equality, or an actual compression/reciprocal miss within the job's
own degree budget. -/
theorem lookup_job_cases {M A : Type} {b : Bundle} {stage : Stage} {roots : Vector Digest}
    {template : NativeGoldHelperVerification.Context (Vector Opening)} {p : Program A} {w : World}
    (caller : RebuiltCaller M b stage roots template p w) (idx : Fin caller.toCaller.origin.ready.jobs.length)
    (dummy : Digest) (D : ℕ)
    (bounds : let req := (caller.toCaller.origin.ready.jobs.get idx).tag.request
      req.table.length*(req.columns-1) ≤ D ∧ req.terminal.logicalLength.val+req.table.length-1 ≤ D)
    (safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step p w)
    (bad : CanonicalLookupMembership.Nonmember (caller.toCaller.data idx) dummy) :
    CanonicalLookupArithmetic.FalsePair (caller.toCaller.data idx) dummy ∨ EqualityLifetime.Event p dummy w ∨ lookupDegreeCheck p D dummy w := by
  let c := caller.toCaller
  let data := c.data idx
  have valid := LookupRequestRebuild.valid caller.rebuilt
  rcases CanonicalLookupMembership.nonmember_covered data valid dummy bad with pair | eqn | compress | reciprocal
  · exact Or.inl pair
  · obtain ⟨before,bytes,frames⟩ := caller.framed
    exact Or.inr (Or.inl (CanonicalLookupEquality.covered data caller.proofDomain.rootsFit
      (ConstructedGoldNativeLookupChallenges.framing c idx) caller.parentDomain before bytes frames dummy safe eqn))
  · obtain ⟨draw,_,head,_,decoded,_⟩ := LookupProducedEndpoints.draws _ _ _ _ (c.job idx).view.produced
    have member := List.mem_of_mem_head? (by rw [head]; rfl)
    obtain ⟨first,⟨recovered⟩⟩ := ConstructedGoldNativeLookupChallenges.source_recovered c idx draw member safe
    let base := CanonicalLookupSourceRecovery.candidate data draw member first recovered
    let cand : FirstCompressionCandidate.Candidate p first.position w :=
      ⟨base,head,FirstCompressionCandidate.budget_of_payload base valid caller.parentDomain.1⟩
    have value : base.draw.value = NativeFieldWire.goldExtensionValue (c.origin.ready.jobs.get idx).output.y :=
      (LookupCompressionKernel.draw_value base).trans (LookupScalarKernel.decoded_value draw.coefficients _ decoded).symm
    have tested : LookupTupleTest.test base dummy base.draw.value := by
      rw [LookupTupleTest.test_full base dummy safe,value]
      exact compress
    exact Or.inr (Or.inr ⟨first.position,Or.inl ⟨cand,bounds.1,LookupCompressionKernel.of_test base dummy tested⟩⟩)
  · obtain ⟨_,draw,_,lastAt,_,⟨budget,collected⟩,_,_⟩ := CanonicalLookupSourceRecovery.endpoints data
    have member := List.mem_of_mem_getLast? (by rw [lastAt]; rfl)
    obtain ⟨first,⟨recovered⟩⟩ := ConstructedGoldNativeLookupChallenges.source_recovered c idx draw member safe
    let cand := CanonicalLookupSourceRecovery.offsetCandidate data draw member first recovered
      (ConstructedGoldNativeLookupChallenges.framing c idx) lastAt
    have event : LookupOffsetKernel.Event cand dummy w := by
      refine ⟨budget,?_⟩
      erw [collected]
      rw [LookupReciprocalStatement.test_full cand.toCandidate dummy _ safe]
      exact reciprocal
    have originalJob := (c.job idx).original
    rw [NativeSharedLookupParent.models_list] at originalJob
    have spec := valid _ originalJob
    exact Or.inr (Or.inr ⟨first.position,Or.inr ⟨_,_,LookupOffsetKernel.complexity cand,bounds.2,
      ⟨⟨cand,rfl,rfl,rfl,NativeTupleLookupConfig.logical_lt_characteristic _ _ _ spec.1⟩,event⟩⟩⟩)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
