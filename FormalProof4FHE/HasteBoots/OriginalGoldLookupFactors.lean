module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarSource
public import FormalProof4FHE.HasteBoots.AllocatedLookupTables
@[expose] public section

/-! Scalar factor factories for the actual original native context and job.
No source table, replacement registry, geometry or polynomial is supplied.
Public producer/equality data remain those of the recovered original job;
their first-exposure measurability is a separate probability obligation. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors
open ClassicalGoldRoleBundle (Bundle Stage parameters roleIndex)
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeFields (Goldilocks)
open NativeExtensionFields (Goldilocks3)
open NativeFieldWire (goldExtensionValue)
open InputIndexedOracle (World)
open MatrixFold (Cube)
noncomputable section

variable (bundle : Bundle) (sourceStage helperStage : Stage)
    (helper : roleIndex helperStage = 1 ∨ roleIndex helperStage = 3)
    (ctx : Context (Vector Opening)) {world : World} {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin ctx world body)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle sourceStage))
    (sameHelper : ctx.helper = parameters bundle helperStage)

include roles in
theorem source_width (slot : Fin ctx.registry.val.length) :
    (parameters bundle sourceStage).width.val = 3+origin.padding :=
  (congrArg (fun pp => pp.width.val) (roles (ctx.registry.val.get slot) (List.get_mem _ _))).symm.trans (origin.registry_dimensions slot).2

include origin roles in
theorem source_rows (slot : Fin ctx.registry.val.length) :
    (parameters bundle sourceStage).numVariables.val = body.sourceVariables :=
  (congrArg (fun pp => pp.numVariables.val) (roles (ctx.registry.val.get slot) (List.get_mem _ _))).symm.trans (origin.registry_dimensions slot).1

include roles in
theorem padding_eq_one (original : ConstructedGoldNativeScalarSource.Original sourceStage) : origin.padding = 1 := by
  obtain ⟨first,head,_⟩ := origin.source
  have positive : 0 < ctx.registry.val.length := by
    by_contra absent
    have empty : ctx.registry.val = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos absent)
    rw [empty] at head
    cases head
  have width := source_width bundle sourceStage ctx origin roles ⟨0,positive⟩
  have four := ConstructedGoldRoleSourceDescriptors.source_width bundle sourceStage original
  omega

include helper sameHelper in
theorem helper_width : ctx.helper.width.val = 3 := by
  rw [sameHelper]
  exact (ConstructedGoldRoleSourceDescriptors.helper_widths bundle helperStage helper).1

include sameHelper in
theorem helper_rows (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index) :
    (parameters bundle helperStage).numVariables.val = NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables :=
  (congrArg (fun pp => pp.numVariables.val) sameHelper).symm.trans
    ((congrArg Fin.val origin.helper_dimensions.1).trans job.view.dimension)

def sourceAt (dummy : Digest) (history : List Observation) (slot : Fin ctx.registry.val.length) :
    Cube body.sourceVariables → Fin (3+origin.padding) → Goldilocks :=
  fun cell lane => ConstructedGoldNativeSource.logical bundle sourceStage dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle sourceStage))) (ctx.registry.val.get slot).root
    history body.sourceVariables cell (Fin.cast (source_width bundle sourceStage ctx origin roles slot).symm lane)

def helperRoot (index : Fin origin.ready.jobs.length) : Digest := ctx.proof.roots.val.get (AllocatedLookupTables.helperIndex origin index)

theorem helperRoot_original (index : Fin origin.ready.jobs.length) :
    ctx.proof.roots.val[index.val]? = some (helperRoot ctx origin index) :=
  List.getElem?_eq_getElem (AllocatedLookupTables.helperIndex origin index).isLt

def helperAt (index : Fin origin.ready.jobs.length) (dummy : Digest) (history : List Observation) :
    Cube (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) → Fin 3 → Goldilocks :=
  let width := (congrArg (fun pp => pp.width.val) sameHelper).symm.trans (helper_width bundle helperStage helper ctx sameHelper)
  fun cell lane => ConstructedGoldNativeSource.logical bundle helperStage dummy
    (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle helperStage))) (helperRoot ctx origin index)
    history (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) cell (Fin.cast width.symm lane)

/-- Equal raw roots at two original slots share a physical factor without
removing either occurrence from the actual registry or native column map. -/
theorem source_alias (dummy : Digest) (history : List Observation) (first second : Fin ctx.registry.val.length)
    (roots : (ctx.registry.val.get first).root = (ctx.registry.val.get second).root) :
    sourceAt bundle sourceStage ctx origin roles dummy history first = sourceAt bundle sourceStage ctx origin roles dummy history second := by
  unfold sourceAt
  rw [roots]

private theorem logical_heq {firstRow secondRow firstWidth secondWidth packing : ℕ}
    (rows : firstRow = secondRow) (width : firstWidth = secondWidth) (left : packing = firstWidth) (right : packing = secondWidth)
    (table : (arity : ℕ) → Cube arity → Fin packing → Goldilocks) :
    HEq (fun cell : Cube firstRow => fun lane : Fin firstWidth => table firstRow cell (Fin.cast left.symm lane))
      (fun cell : Cube secondRow => fun lane : Fin secondWidth => table secondRow cell (Fin.cast right.symm lane)) := by
  subst secondRow secondWidth
  rfl

include roles in
theorem sourceAt_eq_packed (original : ConstructedGoldNativeScalarSource.Original sourceStage)
    (dummy : Digest) (history : List Observation) (slot : Fin ctx.registry.val.length) :
    HEq (sourceAt bundle sourceStage ctx origin roles dummy history slot)
      (ConstructedGoldNativeScalarSource.packed bundle sourceStage original dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle sourceStage))) (ctx.registry.val.get slot).root history) := by
  unfold sourceAt ConstructedGoldNativeScalarSource.packed
  exact logical_heq (source_rows bundle sourceStage ctx origin roles slot).symm
    ((source_width bundle sourceStage ctx origin roles slot).symm.trans (ConstructedGoldRoleSourceDescriptors.source_width bundle sourceStage original))
    (source_width bundle sourceStage ctx origin roles slot) (ConstructedGoldRoleSourceDescriptors.source_width bundle sourceStage original)
    (fun arity => ConstructedGoldNativeSource.logical bundle sourceStage dummy
      (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle sourceStage))) (ctx.registry.val.get slot).root history arity)

include sameHelper in
theorem helperAt_eq_packed (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index)
    (dummy : Digest) (history : List Observation) :
    HEq (helperAt bundle helperStage helper ctx origin sameHelper index dummy history)
      (ConstructedGoldNativeHelperOpening.packed bundle helperStage helper dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle helperStage))) (helperRoot ctx origin index) history) := by
  unfold helperAt ConstructedGoldNativeHelperOpening.packed
  exact logical_heq (helper_rows bundle helperStage ctx origin sameHelper index job).symm rfl
    (ConstructedGoldRoleSourceDescriptors.helper_widths bundle helperStage helper).1
    (ConstructedGoldRoleSourceDescriptors.helper_widths bundle helperStage helper).1
    (fun arity => ConstructedGoldNativeSource.logical bundle helperStage dummy
      (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle helperStage))) (helperRoot ctx origin index) history arity)

variable (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index)

def sourceScalar (dummy : Digest) (history : List Observation) (slot : Fin ctx.registry.val.length) :
    Cube (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables) → Goldilocks3 :=
  ScalarPublicSourceModel.packed (NativeScalarQueryShape.checked_power _ _ _ job.view.shape)
    (sourceAt bundle sourceStage ctx origin roles dummy history slot)

def helperScalar (dummy : Digest) (history : List Observation) :=
  fun cell => PaddedExtension.decode (padding := 0) NativeExtensionFields.goldilocksBasis
    (helperAt bundle helperStage helper ctx origin sameHelper index dummy history cell)

private theorem packed_heq {firstRow secondRow firstLane secondLane firstPadding secondPadding : ℕ}
    (rows : firstRow = secondRow) (lanes : firstLane = secondLane) (width : 3+firstPadding = 3+secondPadding)
    (left : 3+firstPadding = 2^firstLane) (right : 3+secondPadding = 2^secondLane)
    (first : Cube firstRow → Fin (3+firstPadding) → Goldilocks) (second : Cube secondRow → Fin (3+secondPadding) → Goldilocks)
    (same : HEq first second) :
    HEq (ScalarPublicSourceModel.packed left first : Cube (firstLane+firstRow) → Goldilocks3)
      (ScalarPublicSourceModel.packed right second : Cube (secondLane+secondRow) → Goldilocks3) := by
  have padding : firstPadding = secondPadding := Nat.add_left_cancel width
  subst secondRow secondLane secondPadding
  cases same
  rfl

include roles in
theorem sourceScalar_eq_original (original : ConstructedGoldNativeScalarSource.Original sourceStage)
    (dummy : Digest) (history : List Observation) (slot : Fin ctx.registry.val.length) :
    HEq (sourceScalar bundle sourceStage ctx origin roles index job dummy history slot)
      (ConstructedGoldNativeScalarSource.scalar bundle sourceStage original dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle sourceStage))) (ctx.registry.val.get slot).root history) := by
  have width : 3+origin.padding = 3+1 := (source_width bundle sourceStage ctx origin roles slot).symm.trans
    (ConstructedGoldRoleSourceDescriptors.source_width bundle sourceStage original)
  have lanes : NativeScalarQueryShape.laneBits (3+origin.padding) = 2 := congrArg NativeScalarQueryShape.laneBits width
  exact packed_heq (source_rows bundle sourceStage ctx origin roles slot).symm lanes width
    (NativeScalarQueryShape.checked_power _ _ _ job.view.shape) rfl
    (sourceAt bundle sourceStage ctx origin roles dummy history slot)
    (ConstructedGoldNativeScalarSource.packed bundle sourceStage original dummy
      (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle sourceStage))) (ctx.registry.val.get slot).root history)
    (sourceAt_eq_packed bundle sourceStage ctx origin roles original dummy history slot)

private theorem decode_heq {firstRow secondRow : ℕ} (rows : firstRow = secondRow)
    (first : Cube firstRow → Fin 3 → Goldilocks) (second : Cube secondRow → Fin 3 → Goldilocks) (same : HEq first second) :
    HEq (fun cell => PaddedExtension.decode (padding := 0) NativeExtensionFields.goldilocksBasis (first cell))
      (fun cell => PaddedExtension.decode (padding := 0) NativeExtensionFields.goldilocksBasis (second cell)) := by
  subst secondRow
  cases same
  rfl

include sameHelper job in
theorem helperScalar_eq_original (dummy : Digest) (history : List Observation) :
    HEq (helperScalar bundle helperStage helper ctx origin sameHelper index dummy history)
      (ConstructedGoldNativeHelperOpening.scalar bundle helperStage helper dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle helperStage))) (helperRoot ctx origin index) history) :=
  decode_heq (helper_rows bundle helperStage ctx origin sameHelper index job).symm _ _
    (helperAt_eq_packed bundle helperStage helper ctx origin sameHelper index job dummy history)

def partialFactors (dummy : Digest) (history : List Observation) :=
  LookupIdentityCausalReduction.partialTables (helperPadding := 0) job.view
    (fun column => sourceAt bundle sourceStage ctx origin roles dummy history (job.slots.slot column))
    (helperAt bundle helperStage helper ctx origin sameHelper index dummy history)

def fullFactors (dummy : Digest) (history : List Observation) :=
  LookupIdentityCausalReduction.fullTables (helperPadding := 0) job.view
    (fun column => sourceAt bundle sourceStage ctx origin roles dummy history (job.slots.slot column))
    (helperAt bundle helperStage helper ctx origin sameHelper index dummy history)

/-- Prior challenges are read from the retained original completed rounds at
the literal packet ordinal. No independent point list is an input. -/
def prior (body : NativeSharedLookupBody.Bound) (reader : NativeScalarBatchVerifier.CompletedRound) :=
  (body.machine.completed.take reader.packet.round.val).map (fun entry => entry.challenge)

def sumPolynomial (dummy : Digest) (history : List Observation) (reader : NativeScalarBatchVerifier.CompletedRound) : Polynomial Goldilocks3 :=
  ScalarNativeSourceHealing.honest ScalarLookupExpression.sumArity ScalarLookupExpression.sumCoefficient ScalarLookupExpression.sumIndices
    (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables)
    (fun _ => fun cell => PaddedExtension.decode (padding := 0) NativeExtensionFields.goldilocksBasis
      (helperAt bundle helperStage helper ctx origin sameHelper index dummy history cell)) (prior body reader)

def partialPolynomial (dummy : Digest) (history : List Observation) (reader : NativeScalarBatchVerifier.CompletedRound) : Polynomial Goldilocks3 :=
  ScalarNativeSourceHealing.honest ExtensionLookupIdentity.partialArity
    (ExtensionLookupIdentity.partialCoefficient (goldExtensionValue (origin.ready.jobs.get index).output.r)) ExtensionLookupIdentity.partialIndices
    (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables)
    (partialFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history) (prior body reader)

def fullPolynomial (dummy : Digest) (history : List Observation) (reader : NativeScalarBatchVerifier.CompletedRound) : Polynomial Goldilocks3 :=
  ScalarNativeSourceHealing.honest ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient ExtensionLookupIdentity.fullIndices
    (NativeScalarQueryShape.laneBits (3+origin.padding)+body.sourceVariables)
    (fullFactors bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history) (prior body reader)

theorem grammar :
    origin.ready.statement.infos.val[2*index.val]? = some (LookupScalarGrammar.sumInfo origin.geometry.geometry.1) ∧
      origin.ready.statement.infos.val[2*index.val+1]? =
        some (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request) := by
  have native := LookupScalarGrammar.protocol_pair ctx.requests.property.le (NativeSharedLookupParent.models ctx.requests) origin.geometry.geometry.1
    ctx.proof.values.multiplicities ctx.proof.values.roots ctx.proof.roots.property 7 ctx.lookupFuel ctx.equalityFuel
    (LookupExecutionOrigin.childStart NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof world)
    world origin.ready origin.prepared index.val index.isLt
  exact ⟨native.1,native.2.1⟩

theorem sum_degree (dummy : Digest) (history : List Observation) (reader : NativeScalarBatchVerifier.CompletedRound) :
    (sumPolynomial bundle helperStage helper ctx origin sameHelper index dummy history reader).natDegree ≤
      (LookupScalarGrammar.sumInfo origin.geometry.geometry.1).maxMultiplicands.val :=
  ScalarSourcePolynomial.degree _ _ _ _ (LookupScalarGrammar.sum_arity origin.geometry.geometry.1) _ _ _

theorem partial_degree (dummy : Digest) (history : List Observation) (reader : NativeScalarBatchVerifier.CompletedRound)
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val ≠ 2^origin.geometry.geometry.1.val) :
    (partialPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history reader).natDegree ≤
      (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val :=
  ScalarSourcePolynomial.degree _ _ _ _ (LookupScalarGrammar.partial_arity _ _ branch) _ _ _

theorem full_degree (dummy : Digest) (history : List Observation) (reader : NativeScalarBatchVerifier.CompletedRound)
    (branch : (origin.ready.jobs.get index).tag.request.terminal.logicalLength.val = 2^origin.geometry.geometry.1.val) :
    (fullPolynomial bundle sourceStage helperStage helper ctx origin roles sameHelper index job dummy history reader).natDegree ≤
      (LookupScalarGrammar.identityInfo origin.geometry.geometry.1 (origin.ready.jobs.get index).tag.request).maxMultiplicands.val :=
  ScalarSourcePolynomial.degree _ _ _ _ (LookupScalarGrammar.full_arity _ _ branch) _ _ _

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors
