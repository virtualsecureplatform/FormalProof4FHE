module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttOpenings
public import FormalProof4FHE.HasteBoots.NativeGoldNttLinkMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldNttRowExposure
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionExposure
@[expose] public section

/-! Deterministic soundness split of the folded NTT links of the final key
switch of the calibrated native Goldilocks PBS verifier.

For a link with candidate tables `co`, `ev` of its two committed sources and a
primitive table root, one of the following holds (`link_split`): a batch
opening of the link has a wrong claim (`ConstructedGoldPbsNttOpenings.Wrong`);
a received folded polynomial has a compression miss
(`NativeGoldNttLinkEvents.LinkCompressionMiss`); the committed tables have a
row-point miss (`NativeGoldNttLinkEvents.RowMiss`); or the transform relation
holds for both polynomial rows of the committed tables.

For the standard entry and a history that is the log of a program `outer`
(`link_outcome`), the compression miss is a hazard of
`NativeGoldNttCompressionKernel` for `outer` or a receipt event of `outer`,
and the row-point miss is an event of the `NativeGoldNttRowKernel` family.

Applied to the 27 factor views and the extraction candidate of the standard
entry (`increment_split`): `WrongTransform` contradicts the relation of link
13, and `WrongDigits` at level `i` with the relation of link `i` gives
`WrongCoefficientDigits`: the candidate table of coefficient source `i` is not
the canonical radix-`2^5` digit `i` of the negated mask.

Not claimed: any probability bound; any statement about the coefficient digit
sources beyond the definition of `WrongCoefficientDigits` (the radix,
lookup and known-input links are not treated). -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttSplit
open ConstructedGoldPbsNttLinks (table rows Link)
open ConstructedGoldPbsNttOpenings (Wrong)
open ConstructedGoldPbsIncrementSplit (Factors nttRoot WrongDigits WrongTransform digitRows resultRows)
open ConstructedGoldPbsAmbientSplit (View candidate)
open ConstructedGoldPbsAlgebraicWork (parameters)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldNttLinkEvents (sourceRows transform points RowMiss LinkCompressionMiss)
open NativeGoldNttRelationWire (log rowVariables)
open NativeGoldKeySwitchProductCandidates (natural)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeBlindRotation (Poly Cipher digit)
open NativeFieldRepresentation (goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem forall₂_right {α β : Type} {relation : α → β → Prop} {left : List α} {right : List β}
    (related : List.Forall₂ relation left right) (index : ℕ) (value : β) (found : right[index]? = some value) :
    ∃ other, left[index]? = some other ∧ relation other value := by
  induction related generalizing index with
  | nil => cases found
  | cons head _ ih =>
    cases index with
    | zero =>
      cases Option.some.inj found
      exact ⟨_,rfl,head⟩
    | succ index => exact ih index found

/-- A compressed folded row has the lane width of the shape. -/
theorem compressed_length (shape : NativeGoldNttRelationWire.Shape) (pairs : List NativeGoldCoefficientsQuery.Pair)
    (row value : NativeLookupRequestWire.Row)
    (computed : NativeGoldNttRelationData.compressedValue shape pairs row = some value) :
    value.val.length = shape.width.val := by
  obtain ⟨result,evaluated,packed⟩ := Option.bind_eq_some_iff.mp computed
  rw [NativeGoldNttRelationData.vector_spec _ _ packed]
  exact NativeGoldPackedFold.evaluate_length _ _ _ evaluated

/-- For two rows of size `2^10`, the transform relation of the flat tables is
the transform relation of their two polynomial rows. -/
theorem relation_rows {w : ℕ} (L rv : ℕ) (size : L = 10) (count : rv = 1) (psi : Goldilocks) (co ev : ℕ → Fin w → Goldilocks) :
    NTTRowCheck.Relation (transform L psi) (sourceRows L rv co) (sourceRows L rv ev) ↔
      ∀ half, BlindRotationNTT.transform 10 psi (rows co half) = rows ev half := by
  subst size count
  constructor
  · intro related half
    let row : MatrixFold.Cube 1 := (half,())
    exact (congrArg (transform 10 psi) (ConstructedGoldPbsNttLinks.rows_sourceRows co row)).symm.trans
      ((related row).trans (ConstructedGoldPbsNttLinks.rows_sourceRows ev row))
  · intro related row
    rw [ConstructedGoldPbsNttLinks.rows_sourceRows,ConstructedGoldPbsNttLinks.rows_sourceRows]
    exact related row.1

variable {Memory : Type} {ctx : Context Memory} {world : World} {prior : Prefix Memory} {reached : Reached Memory}
  {history : List Observation}

/-- The key of the coefficient source of a link is the hash of the parameter
object in this world with the committed root. -/
theorem Link.keys {slot : ℕ} (link : Link ctx world prior reached history slot) :
    link.coefficientKey = (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters ctx.monomial.accumulator.radix.ntt.bundle)),
        link.child.call.coefficients.root) ∧
      link.evaluationKey = (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters ctx.monomial.accumulator.radix.ntt.bundle)),
        link.child.call.evaluations.root) := by
  obtain ⟨first,second⟩ := link.hashed
  rw [GoldContextCollision.context_run] at first second
  unfold Link.coefficientKey Link.evaluationKey
  rw [← Option.some.inj first,← Option.some.inj second]
  exact ⟨rfl,rfl⟩

/-- Deterministic split of one link with a primitive table root. -/
theorem link_split {slot : ℕ} (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : Digest) (link : Link ctx world prior reached history slot)
    (primitive : IsPrimitiveRoot (NativeGoldSolinas.value link.child.work.bound.root)
      (2^(log reached.product.front.shape.polynomialSize.val+1))) :
    (∃ receipt ∈ link.child.completion.receipts, Wrong ctx.monomial.accumulator.radix.ntt.bundle dummy
        (receipt.call.context (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel receipt.before)
        world receipt.work history) ∨
      LinkCompressionMiss (log reached.product.front.shape.polynomialSize.val) (rowVariables reached.product.front.shape)
        link.child.work.compression.pairs (link.co dummy reached.product.front.shape.width.val)
        (link.ev dummy reached.product.front.shape.width.val)
        (points reached.product.front.shape.width.val (rowVariables reached.product.front.shape) link.child.work.rows.values)
        (link.child.call.proof.coefficients.val.map (fun row => row.val))
        (link.child.call.proof.evaluations.val.map (fun row => row.val)) ∨
      RowMiss (log reached.product.front.shape.polynomialSize.val) (rowVariables reached.product.front.shape)
        (NativeGoldSolinas.value link.child.work.bound.root) (link.co dummy reached.product.front.shape.width.val)
        (link.ev dummy reached.product.front.shape.width.val)
        (points reached.product.front.shape.width.val (rowVariables reached.product.front.shape) link.child.work.rows.values) ∨
      NTTRowCheck.Relation (transform (log reached.product.front.shape.polynomialSize.val) (NativeGoldSolinas.value link.child.work.bound.root))
        (sourceRows (log reached.product.front.shape.polynomialSize.val) (rowVariables reached.product.front.shape)
          (link.co dummy reached.product.front.shape.width.val))
        (sourceRows (log reached.product.front.shape.polynomialSize.val) (rowVariables reached.product.front.shape)
          (link.ev dummy reached.product.front.shape.width.val)) := by
  classical
  let bundle := ctx.monomial.accumulator.radix.ntt.bundle
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  by_cases wrong : ∃ receipt ∈ link.child.completion.receipts, Wrong bundle dummy
      (receipt.call.context (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel receipt.before)
      world receipt.work history
  · exact Or.inl wrong
  right
  have facts := NativeGoldNttRelationProgram.initialized link.context batch link.child.memory world link.child.work link.child.completion
    link.checked
  have bound := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ world link.child.work.bound facts.binding
  have prepared := NativeGoldNttRelationData.prepare_spec _ _ _ _ _ facts.obligations
  have width : reached.product.front.shape.width.val = (parameters bundle).width.val :=
    (ConstructedGoldPbsNttLinks.shape memory work progress computed).2.1.trans
      (ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients).2.1.symm
  obtain ⟨coefficient,evaluation,coMember,evMember,coSource,evSource,coQuery,evQuery,coValue,evValue⟩ :=
    ConstructedGoldPbsNttLinks.openings link
  have opened : ∀ (receipt : NativeGoldNttRelationOpenings.Receipt Memory), receipt ∈ link.child.completion.receipts →
      ∀ (j : ℕ) (query : NativeGoldPcsWire.Query) (value : NativeLookupRequestWire.Row),
        receipt.call.query.val[j]? = some query → receipt.call.value.val[j]? = some value →
        value.val.length = reached.product.front.shape.width.val →
        value.val.map goldValue = List.ofFn (NativeGoldTailSource.fold reached.product.front.shape.width.val query.models
          (table bundle dummy history
            (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle)),receipt.call.source.root)
            reached.product.front.shape.width.val) 0) := by
    intro receipt member j query value queryAt valueAt length
    have same := (ConstructedGoldPbsNttLinks.member_accepted memory work progress computed link receipt member).1
    have checked := facts.receipts receipt member
    have original := (NativeGoldBatchPcsProgram.completed_origin
      (receipt.call.context (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel receipt.before)
      batch (nativeContext ctx prior).front.workerFuel receipt.memory world receipt.work receipt.completion checked.1).prepared
    have equal := ConstructedGoldPbsNttOpenings.context_eq bundle
      (receipt.call.context (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel receipt.before) same
    rw [← equal] at original
    rw [width] at length ⊢
    exact ConstructedGoldPbsNttOpenings.claims bundle dummy _ world receipt.work history original
      (fun failed => wrong ⟨receipt,member,failed⟩) j query value queryAt valueAt length
  obtain ⟨coKey,evKey⟩ := Link.keys link
  have coClaims : ∀ (j : ℕ) (query : NativeGoldPcsWire.Query) (value : NativeLookupRequestWire.Row),
      link.child.work.obligations.queries.val[j]? = some query → link.child.work.obligations.coefficients.val[j]? = some value →
      value.val.map goldValue = List.ofFn (NativeGoldTailSource.fold reached.product.front.shape.width.val query.models
        (link.co dummy reached.product.front.shape.width.val) 0) := by
    intro j query value queryAt valueAt
    obtain ⟨row,_,compressed⟩ := forall₂_right prepared.2.1 j value valueAt
    have claim := opened coefficient coMember j query value (by rw [coQuery]; exact queryAt) (by rw [coValue]; exact valueAt)
      (compressed_length _ _ _ _ compressed)
    rw [coSource] at claim
    unfold Link.co
    rw [coKey]
    exact claim
  have evClaims : ∀ (j : ℕ) (query : NativeGoldPcsWire.Query) (value : NativeLookupRequestWire.Row),
      link.child.work.obligations.queries.val[j]? = some query → link.child.work.obligations.evaluations.val[j]? = some value →
      value.val.map goldValue = List.ofFn (NativeGoldTailSource.fold reached.product.front.shape.width.val query.models
        (link.ev dummy reached.product.front.shape.width.val) 0) := by
    intro j query value queryAt valueAt
    obtain ⟨row,_,compressed⟩ := forall₂_right prepared.2.2 j value valueAt
    have claim := opened evaluation evMember j query value (by rw [evQuery]; exact queryAt) (by rw [evValue]; exact valueAt)
      (compressed_length _ _ _ _ compressed)
    rw [evSource] at claim
    unfold Link.ev
    rw [evKey]
    exact claim
  rcases NativeGoldNttLinkMeaning.link_cases link.context batch link.child.memory world link.child.work link.child.completion facts
      link.child.work.bound.root bound.2.2.1 primitive _ _ coClaims evClaims with miss | pass
  · exact Or.inl miss
  · by_cases related : NTTRowCheck.Relation
        (transform (log reached.product.front.shape.polynomialSize.val) (NativeGoldSolinas.value link.child.work.bound.root))
        (sourceRows (log reached.product.front.shape.polynomialSize.val) (rowVariables reached.product.front.shape)
          (link.co dummy reached.product.front.shape.width.val))
        (sourceRows (log reached.product.front.shape.polynomialSize.val) (rowVariables reached.product.front.shape)
          (link.ev dummy reached.product.front.shape.width.val))
    · exact Or.inr (Or.inr related)
    · exact Or.inr (Or.inl ⟨related,pass⟩)

/-- Reader of both sides of a link: the common decoder of the final-coefficient parameter object. -/
def read (bundle : Bundle) (dummy : Digest) : NativeGoldNttRowKernel.Reader :=
  fun _ key log width => ConstructedGoldPbsProductCandidates.reader bundle dummy 0 key log width

/-- The candidate table of some coefficient digit source, keyed by the hash
of the final-coefficient parameter object and the committed root number
`level`, is not the canonical radix-`2^5` digit `level` of the negated mask. -/
def WrongCoefficientDigits (bundle : Bundle) (dummy : Digest) (world : World) (history : List Observation)
    (roots : List Digest) (mask : Poly goldilocksModulus (2^10)) : Prop :=
  ∃ (level : Fin 13) (root : Digest) (half : Bool), roots[level.val]? = some root ∧
    rows (table bundle dummy history
      (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle)),root) 4) half ≠ digit 5 level (-mask)

theorem Link.co_cast {slot : ℕ} (dummy : Digest) (link : Link ctx world prior reached history slot) (first second : ℕ)
    (same : first = second) : rows (link.co dummy first) = rows (link.co dummy second) := by
  subst same
  rfl

theorem Link.ev_cast {slot : ℕ} (dummy : Digest) (link : Link ctx world prior reached history slot) (first second : ℕ)
    (same : first = second) : rows (link.ev dummy first) = rows (link.ev dummy second) := by
  subst same
  rfl

theorem event_cast {A : Type} (reader : NativeGoldNttRowKernel.Reader) (outer : OracleProgram.Program A) (world : World)
    (L rv w : ℕ) (size : L = 10) (count : rv = 1) (width : w = 4)
    (event : FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family reader L rv w) outer world) :
    FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family reader 10 1 4) outer world := by
  subst size count width
  exact event

/-- The decoded rows of a factor opening the evaluation root of a link. -/
theorem factor_rows {slot factorSlot : ℕ} {dummy : Digest} (link : Link ctx world prior reached history slot)
    (factor : ConstructedGoldPbsIncrementSplit.Factor dummy ctx world prior reached history factorSlot)
    (root : factor.receipt.call.source.root = link.child.call.evaluations.root) :
    factor.rows (2^10) = rows (link.ev dummy 4) := by
  have width : factor.receipt.call.source.parameters.width.val = 4 := by
    rw [factor.parameters]
    exact (ClassicalGoldRoleBundle.stage_geometry ctx.monomial.accumulator.radix.ntt.bundle .finalCoefficients).2.1
  unfold ConstructedGoldPbsIncrementSplit.Factor.rows
  rw [← ConstructedGoldPbsNttLinks.rows_natural (NativeGoldSingleSourceMeaning.View.cube factor.view radius) 4 width (by decide),
    ConstructedGoldPbsNttLinks.evaluation_factor link factor root 4]

theorem result_root {dummy : Digest} (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (link : Link ctx world prior reached history reached.product.front.bound.digits.val)
    {slot : ℕ} (same : slot = 2*reached.product.front.bound.digits.val)
    (factor : ConstructedGoldPbsIncrementSplit.Factor dummy ctx world prior reached history slot) :
    factor.receipt.call.source.root = link.child.call.evaluations.root := by
  subst same
  exact ConstructedGoldPbsNttLinks.result_root memory work progress computed link factor

/-- One link of the standard entry in the log of `outer`, with a primitive
table root: a wrong batch claim, a row-point event, a compression hazard or
receipt event of `outer`, or the transform relation of the candidate rows. -/
theorem link_outcome {A Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (outer : OracleProgram.Program A) (prior : Prefix Memory) (reached : Reached Memory)
    (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    {slot : ℕ} (link : Link (ConstructedGoldClassicalStandardEntry.original ctx) world prior reached (run outer world).run.2 slot) :
    (∃ receipt ∈ link.child.completion.receipts, Wrong ctx.bundle dummy
        (receipt.call.context (nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior).front.tables
          (nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior).front.fieldFuel receipt.before)
        world receipt.work (run outer world).run.2) ∨
      FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read ctx.bundle dummy) 10 1 4) outer world ∨
      ((∃ position, NativeGoldNttCompressionKernel.Hazard outer (read ctx.bundle dummy) 8 4
          NativeGoldNttCompressionKernel.productionRoundRate position world) ∨
        ProgramReceiptCoverage.Bad outer world ∨ ProgramReceiptCollision.Bad outer world) ∨
      ∀ half, BlindRotationNTT.transform 10 (nttRoot ctx.runtime.tables) (rows (link.co dummy 4) half) = rows (link.ev dummy 4) half := by
  have sizes := ConstructedGoldPbsNttLinks.shape (ctx := ConstructedGoldClassicalStandardEntry.original ctx) memory work progress computed
  have size : log reached.product.front.shape.polynomialSize.val = 10 := by
    rw [sizes.1]
    decide
  have count : rowVariables reached.product.front.shape = 1 := by
    unfold rowVariables
    rw [sizes.2.2]
    decide
  have facts := NativeGoldNttRelationProgram.initialized link.context ctx.batch link.child.memory world link.child.work
    link.child.completion link.checked
  have bound := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ world link.child.work.bound facts.binding
  have loaded : ctx.runtime.tables.load (log reached.product.front.shape.polynomialSize.val) = some link.child.work.bound.root :=
    bound.2.2.1
  have psi : nttRoot ctx.runtime.tables = NativeGoldSolinas.value link.child.work.bound.root := by
    rw [size] at loaded
    unfold nttRoot
    rw [loaded]
    rfl
  have primitive' : IsPrimitiveRoot (NativeGoldSolinas.value link.child.work.bound.root)
      (2^(log reached.product.front.shape.polynomialSize.val+1)) := by
    rw [size,← psi]
    exact primitive
  rcases link_split (ctx := ConstructedGoldClassicalStandardEntry.original ctx) memory work progress computed dummy link primitive' with
    wrong | miss | miss | related
  · exact Or.inl wrong
  · exact Or.inr (Or.inr (Or.inl (NativeGoldNttCompressionExposure.compression_event_production dummy outer link.context ctx.batch
      link.child.memory world link.child.work link.child.completion link.checked link.observed link.framed sizes.2.1 sizes.1
      (read ctx.bundle dummy) miss)))
  · exact Or.inr (Or.inl (event_cast (read ctx.bundle dummy) outer world _ _ _ size count sizes.2.1
      (NativeGoldNttRowExposure.row_event dummy outer link.context ctx.batch link.child.memory world link.child.work
        link.child.completion link.checked link.observed link.framed
        (show 0 < rowVariables reached.product.front.shape by rw [count]; decide) (read ctx.bundle dummy)
        link.child.work.bound.root loaded miss)))
  · refine Or.inr (Or.inr (Or.inr (fun half => ?_)))
    have at_ := (relation_rows _ _ size count (NativeGoldSolinas.value link.child.work.bound.root)
      (link.co dummy reached.product.front.shape.width.val) (link.ev dummy reached.product.front.shape.width.val)).mp related half
    rw [← psi,Link.co_cast dummy link reached.product.front.shape.width.val 4 sizes.2.1,
      Link.ev_cast dummy link reached.product.front.shape.width.val 4 sizes.2.1] at at_
    exact at_

/-- With a primitive table root and views of the final coefficient source and
of all factors in the log of `outer`, a wrong digit evaluation source or a
wrong result transform is a wrong batch claim of some link, a row-point event,
a compression hazard or receipt event of `outer`, or a wrong coefficient digit source. -/
theorem increment_split {A Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory)
    (memory : Memory) (world : World) (outer : OracleProgram.Program A)
    (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist (run outer world).run.2)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)))
    {prepared : NativeGoldPcsWorkers.Prepared}
    (view : View dummy (ConstructedGoldClassicalStandardEntry.original ctx) world prior reached work prepared (run outer world).run.2)
    (factors : Factors dummy (ConstructedGoldClassicalStandardEntry.original ctx) world prior reached (run outer world).run.2)
    (size : 2^work.claim.query.length*
      ((ConstructedGoldClassicalExtractionObligations.nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior
        reached).input.parameters 0).width.val = 2*1024)
    (mask : Poly goldilocksModulus (2^10))
    (wrong : WrongDigits (nttRoot ctx.runtime.tables) mask factors ∨
      WrongTransform (nttRoot ctx.runtime.tables) factors
        (NativeGoldExtractionCandidateCipher.increment
          (ConstructedGoldClassicalExtractionObligations.nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior reached)
          work size
          (candidate dummy (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
            view radius))) :
    (∃ (slot : ℕ) (link : Link (ConstructedGoldClassicalStandardEntry.original ctx) world prior reached (run outer world).run.2 slot),
        ∃ receipt ∈ link.child.completion.receipts, Wrong ctx.bundle dummy
          (receipt.call.context (nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior).front.tables
            (nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior).front.fieldFuel receipt.before)
          world receipt.work (run outer world).run.2) ∨
      FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read ctx.bundle dummy) 10 1 4) outer world ∨
      ((∃ position, NativeGoldNttCompressionKernel.Hazard outer (read ctx.bundle dummy) 8 4
          NativeGoldNttCompressionKernel.productionRoundRate position world) ∨
        ProgramReceiptCoverage.Bad outer world ∨ ProgramReceiptCollision.Bad outer world) ∨
      WrongCoefficientDigits ctx.bundle dummy world (run outer world).run.2
        (nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior).front.input.proof.coefficients.val mask := by
  have digits := ConstructedGoldPbsIncrementSplit.standard_digits ctx memory world prior reached work progress computed
  have each : ∀ slot, slot ≤ reached.product.front.bound.digits.val →
      ((∃ (slot : ℕ) (link : Link (ConstructedGoldClassicalStandardEntry.original ctx) world prior reached (run outer world).run.2 slot),
        ∃ receipt ∈ link.child.completion.receipts, Wrong ctx.bundle dummy
          (receipt.call.context (nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior).front.tables
            (nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior).front.fieldFuel receipt.before)
          world receipt.work (run outer world).run.2) ∨
      FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read ctx.bundle dummy) 10 1 4) outer world ∨
      ((∃ position, NativeGoldNttCompressionKernel.Hazard outer (read ctx.bundle dummy) 8 4
          NativeGoldNttCompressionKernel.productionRoundRate position world) ∨
        ProgramReceiptCoverage.Bad outer world ∨ ProgramReceiptCollision.Bad outer world)) ∨
      ∃ link : Link (ConstructedGoldClassicalStandardEntry.original ctx) world prior reached (run outer world).run.2 slot,
        ∀ half, BlindRotationNTT.transform 10 (nttRoot ctx.runtime.tables) (rows (link.co dummy 4) half) = rows (link.ev dummy 4) half := by
    intro slot inside
    obtain ⟨link⟩ := ConstructedGoldPbsNttLinks.link (ctx := ConstructedGoldClassicalStandardEntry.original ctx) memory work progress
      computed observed slot inside
    rcases link_outcome dummy ctx memory world outer prior reached work progress computed primitive link with
      batch | row | compression | related
    · exact Or.inl (Or.inl ⟨slot,link,batch⟩)
    · exact Or.inl (Or.inr (Or.inl row))
    · exact Or.inl (Or.inr (Or.inr compression))
    · exact Or.inr ⟨link,related⟩
  rcases wrong with ⟨level,half,different⟩ | ⟨half,different⟩
  · have inside : level.val < reached.product.front.bound.digits.val := by
      rw [digits]
      exact level.isLt
    rcases each level.val inside.le with charged | ⟨link,related⟩
    · rcases charged with batch | row | compression
      · exact Or.inl batch
      · exact Or.inr (Or.inl row)
      · exact Or.inr (Or.inr (Or.inl compression))
    · refine Or.inr (Or.inr (Or.inr ⟨level,link.child.call.coefficients.root,half,link.coefficientRoot,fun equal => different ?_⟩))
      have decoded : ConstructedGoldPbsIncrementSplit.digitRows factors level = rows (link.ev dummy 4) :=
        factor_rows link _ (ConstructedGoldPbsNttLinks.digit_root (ctx := ConstructedGoldClassicalStandardEntry.original ctx)
          memory work progress computed inside link _)
      have key : link.co dummy 4 = table ctx.bundle dummy (run outer world).run.2
          (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters ctx.bundle)),link.child.call.coefficients.root) 4 := by
        unfold Link.co
        rw [(Link.keys link).1]
        rfl
      rw [decoded,← related half,key,equal]
  · rcases each reached.product.front.bound.digits.val le_rfl with charged | ⟨link,related⟩
    · rcases charged with batch | row | compression
      · exact Or.inl batch
      · exact Or.inr (Or.inl row)
      · exact Or.inr (Or.inr (Or.inl compression))
    · refine (different ?_).elim
      have decoded : ConstructedGoldPbsIncrementSplit.resultRows factors = rows (link.ev dummy 4) :=
        factor_rows link _ (result_root (ctx := ConstructedGoldClassicalStandardEntry.original ctx) memory work progress computed link
          (by rw [digits]) _)
      have width : ((ConstructedGoldClassicalExtractionObligations.nativeContext (ConstructedGoldClassicalStandardEntry.original ctx)
          prior reached).input.parameters 0).width.val = 4 :=
        (ClassicalGoldRoleBundle.stage_geometry ctx.bundle .finalCoefficients).2.1
      have proposed : NativeGoldExtractionCandidateCipher.increment
          (ConstructedGoldClassicalExtractionObligations.nativeContext (ConstructedGoldClassicalStandardEntry.original ctx) prior reached)
          work size
          (candidate dummy (ConstructedGoldClassicalStandardEntry.original ctx) memory world prior reached work progress computed
            view radius) = rows (link.co dummy 4) :=
        (ConstructedGoldPbsIncrementSplit.increment_eq_halves _ work size _).trans
          ((ConstructedGoldPbsNttLinks.rows_natural _ 4 width (by decide)).symm.trans
            (congrArg rows (ConstructedGoldPbsNttLinks.coefficient_extraction
              (ctx := ConstructedGoldClassicalStandardEntry.original ctx) memory work progress computed link view 4)))
      rw [proposed,decoded]
      exact related half

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttSplit
