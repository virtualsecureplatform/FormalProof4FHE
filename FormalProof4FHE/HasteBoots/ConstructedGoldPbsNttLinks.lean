module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsProductCandidates
public import FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension
public import FormalProof4FHE.HasteBoots.NativeGoldNttCoefficientReceipt
public import FormalProof4FHE.HasteBoots.NativeGoldNttLinkEvents
@[expose] public section

/-! The fourteen folded NTT links of the final key switch of the calibrated
native Goldilocks PBS verifier, at the constructed level. Link `slot` (`0..13`)
is the accepted NTT child with that index of the key-switch NTT loop; it
commits a coefficient source and an evaluation source and opens each by one
batch-PCS call (index 0: coefficients, index 1: evaluations).

All three key-switch parameter roles 0 (coefficient sources), 1 (evaluation
sources) and 2 (public key sources) are the final-coefficient parameter object
of the bundle, so every committed source of a link has the candidate table
`table`: the common decoder of that object at the source key (context digest,
root) with the owner log selected by the history. No batch opening view is
needed to define it.

Claimed: for an accepted key-switch entry run observed in a history, every
slot up to the digit count has a `Link` (accepted child, both source keys,
framed incoming transcript); the NTT shape is (1024,4,2); both batch receipts
of a link are accepted runs in the history inside the native framing domain
(`member_accepted`, `openings`);
the candidate table of the evaluation source of link `i` is the natural
reading of the view cube of key-product factor `2*i`, and the candidate table
of the coefficient source of link 13 is the natural reading of the final
extraction candidate; `rows` of a natural reading is the mask/body layout
`halves` of the cube.

Not claimed: any probability bound; correctness of any batch claim. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttLinks
open ConstructedGoldPbsIncrementSplit (Factor halves flat)
open ConstructedGoldPbsProductCandidates (reader)
open ConstructedGoldPbsAlgebraicWork (parameters)
open ConstructedGoldPbsOpeningWork (targetOrigin)
open ConstructedGoldPbsAmbientSplit (View candidate)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldRelationCandidates (reading)
open NativeGoldKeySwitchProductCandidates (natural)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldNttLinkEvents (block sourceRows)
open NativeGoldKeySwitchMeaning (address)
open NativeCanonicalLookupWire (Source)
open NativeBlindRotation (Cipher)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Candidate table of the committed source `key` (context digest, root) in
`history`: the common decoder of the final-coefficient parameter object with
the owner log selected by `history`, in natural cell/lane order. -/
def table (bundle : Bundle) (dummy : Digest) (history : List Observation) (key : Source) (width : ℕ) : ℕ → Fin width → Goldilocks :=
  reader bundle dummy 0 key (SourceHistoryOwnerLog.selected history key.1 key.2) width

/-- The two polynomial rows of a flat table of two rows of size `2^10`. -/
def rows {w : ℕ} (flatTable : ℕ → Fin w → Goldilocks) : Cipher goldilocksModulus (2^10) :=
  fun half => block 10 flatTable (if half then 1 else 0)

theorem rows_sourceRows {w : ℕ} (flatTable : ℕ → Fin w → Goldilocks) (row : MatrixFold.Cube 1) :
    sourceRows 10 1 flatTable row = rows flatTable row.1 := by
  obtain ⟨bit,_⟩ := row
  unfold sourceRows rows
  rw [FlatMatrixFold.index_succ_val]
  cases bit <;> rfl

/-- The natural reading at cell `position/w`, lane `position%w` is the flat reading. -/
theorem natural_flat {n w : ℕ} (cube : MatrixFold.Cube n → Fin w → Goldilocks) (positive : 0 < w) (position : ℕ)
    (lane : position%w < w) : natural cube w (position/w) ⟨position%w,lane⟩ = flat cube position := by
  by_cases inside : position < 2^n*w
  · exact (ConstructedGoldPbsProductExposure.flat_natural cube w rfl _ inside lane).symm
  · rw [ConstructedGoldPbsProductExposure.flat_outside cube _ inside]
    unfold natural
    rw [dite_eq_right]
    rintro ⟨cell,_⟩
    exact inside (by
      calc
        _ = w*(position/w)+position%w := (Nat.div_add_mod _ _).symm
        _ < w*(position/w)+w := Nat.add_lt_add_left (Nat.mod_lt _ positive) _
        _ = (position/w+1)*w := by ring
        _ ≤ 2^n*w := Nat.mul_le_mul_right _ cell)

/-- Rows of the natural reading of a cube are its mask/body halves. -/
theorem rows_natural {n w : ℕ} (cube : MatrixFold.Cube n → Fin w → Goldilocks) (width : ℕ) (same : w = width)
    (positive : 0 < width) : rows (natural cube width) = halves (2^10) cube := by
  subst same
  funext half index
  have position : address (2^10) half index = (if half then 1 else 0)*2^10+index.val := by
    cases half <;> simp [address]
  unfold rows block halves
  rw [dite_eq_left positive,position]
  exact natural_flat cube positive _ _

variable {Memory : Type}

/-- The accepted NTT child with index `slot` of the key-switch NTT loop,
observed in `history`. -/
structure Link (ctx : Context Memory) (world : World) (prior : Prefix Memory) (reached : Reached Memory)
    (history : List Observation) (slot : ℕ) where
  child : NativeGoldPbsNttLoop.Receipt Memory
  member : child ∈ reached.product.ntt.receipts
  index : child.call.index = slot
  coefficients : child.call.coefficients.parameters = parameters ctx.monomial.accumulator.radix.ntt.bundle
  evaluations : child.call.evaluations.parameters = parameters ctx.monomial.accumulator.radix.ntt.bundle
  coefficientRoot : (nativeContext ctx prior).front.input.proof.coefficients.val[slot]? = some child.call.coefficients.root
  evaluationRoot : (nativeContext ctx prior).front.input.proof.evaluations.val[slot]? = some child.call.evaluations.root
  checked : NativeGoldPbsNttLoop.Checked (nativeContext ctx prior).front.tables reached.product.front.shape
    (nativeContext ctx prior).front.fieldFuel ctx.monomial.accumulator.radix.ntt.batch (nativeContext ctx prior).front.workerFuel world child
  observed : (run (NativeGoldNttRelationProgram.program
    (child.call.context (nativeContext ctx prior).front.tables reached.product.front.shape (nativeContext ctx prior).front.fieldFuel
      (nativeContext ctx prior).front.workerFuel child.before) ctx.monomial.accumulator.radix.ntt.batch child.memory) world).run.2.Sublist history
  framed : Framed child.before

variable {ctx : Context Memory} {world : World} {prior : Prefix Memory} {reached : Reached Memory} {history : List Observation}

/-- The native NTT relation context of a link. -/
abbrev Link.context {slot : ℕ} (link : Link ctx world prior reached history slot) : NativeGoldNttRelationProgram.Context :=
  link.child.call.context (nativeContext ctx prior).front.tables reached.product.front.shape (nativeContext ctx prior).front.fieldFuel
    (nativeContext ctx prior).front.workerFuel link.child.before

/-- Key of the coefficient source of a link. -/
def Link.coefficientKey {slot : ℕ} (link : Link ctx world prior reached history slot) : Source :=
  (link.child.work.bound.contexts.1,link.child.call.coefficients.root)

/-- Key of the evaluation source of a link. -/
def Link.evaluationKey {slot : ℕ} (link : Link ctx world prior reached history slot) : Source :=
  (link.child.work.bound.contexts.2,link.child.call.evaluations.root)

/-- Candidate table of the coefficient source of a link. -/
def Link.co {slot : ℕ} (dummy : Digest) (link : Link ctx world prior reached history slot) (width : ℕ) :=
  table ctx.monomial.accumulator.radix.ntt.bundle dummy history link.coefficientKey width

/-- Candidate table of the evaluation source of a link. -/
def Link.ev {slot : ℕ} (dummy : Digest) (link : Link ctx world prior reached history slot) (width : ℕ) :=
  table ctx.monomial.accumulator.radix.ntt.bundle dummy history link.evaluationKey width

/-- The NTT shape of the key switch is (1024,4,2). -/
theorem shape (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    reached.product.front.shape.polynomialSize.val = 1024 ∧ reached.product.front.shape.width.val = 4 ∧
      reached.product.front.shape.numPolynomials.val = 2 := by
  let original := ctx.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have linked := NativeGoldKeySwitchPrefix.links_origin (nativeContext ctx prior).front reached.product.front.bound reached.product.front.table
    reached.product.front.work reached.product.front.input world reached.product.front front.links
  have constructed := NativeGoldNttRelationWire.construct_spec _ _ _ reached.product.front.shape linked.2.2.2.2.2
  obtain ⟨arity,width,_,_⟩ := ClassicalGoldRoleBundle.stage_geometry original.bundle .finalCoefficients
  have arity' : ((nativeContext ctx prior).front.input.parameters 0).numVariables.val = 9 := arity
  have width' : ((nativeContext ctx prior).front.input.parameters 0).width.val = 4 := width
  refine ⟨by rw [constructed.1]; exact dimensions.1,by rw [constructed.2.1]; exact width',?_⟩
  rw [constructed.2.2.1,arity',width',dimensions.1]
  decide

/-- Every slot up to the digit count has a link in every history containing
the verifier's observations. -/
theorem link (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (observed : (run (program ctx memory) world).run.2.Sublist history)
    (slot : ℕ) (inside : slot ≤ reached.product.front.bound.digits.val) :
    Nonempty (Link ctx world prior reached history slot) := by
  let original := ctx.monomial.accumulator.radix.ntt
  have frames := ConstructedGoldClassicalMonomialFrames.initialized_full ctx memory world prior reached _ computed
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2
  have dimensions := ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions ctx memory world prior reached work progress computed
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front original.single original.batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have small := ConstructedGoldPbsProductFrames.bounds ctx prior
  obtain ⟨child,member,index,co,ev,coRoot,evRoot,_,checked,log⟩ := NativeGoldKeySwitchNttHistory.initialized_at (nativeContext ctx prior).front
    original.single original.batch prior.progress.memory world reached.product.front reached.product.ntt reached.product.context _
    native.front slot inside
  have inPrefix := NativeGoldKeySwitchNttHistory.ntt_observed (nativeContext ctx prior).front original.single original.batch
    prior.progress.memory world reached.product.front reached.product.ntt reached.product.context _ native.front
  have inSwitch : (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front original.single original.batch prior.progress.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) original.single original.batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchProgram.program_observations (nativeContext ctx prior) original.single original.batch prior.progress.memory world reached _ actual.2]
    exact List.sublist_append_left _ _
  have inHistory := ((log.trans inPrefix).trans inSwitch).trans
    ((ConstructedGoldClassicalExtractionHistory.keySwitch_observed ctx memory world prior reached work progress computed).trans observed)
  have bound := NativeGoldKeySwitchBindingFrames.binding (nativeContext ctx prior).front.parent (nativeContext ctx prior).front.input world
    reached.product.front.bound front.bound dimensions.2.2.1.le dimensions.2.2.2.le
  have tableAt := NativeGoldKeySwitchTables.input_spec (nativeContext ctx prior).front.input reached.product.front.table front.table
  have tableSize : reached.product.front.table.values.length ≤ 2048 := by
    rw [tableAt.2.1,List.length_append,List.length_map,List.length_take]
    have := dimensions.2.2.1
    omega
  have input := NativeGoldKeySwitchInputFrames.program
    (NativeGoldKeySwitchPrefix.inputContext (nativeContext ctx prior).front reached.product.front.bound reached.product.front.table)
    original.single prior.progress.memory world reached.product.front.work reached.product.front.input front.input tableSize (small 3)
  have sizes := shape memory work progress computed
  have items : ∀ item ∈ NativeGoldKeySwitchWire.nttItems (nativeContext ctx prior).front.input,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21) := by
    intro item inItems
    have pair := List.of_mem_zip (List.of_mem_zip inItems).1
    obtain ⟨_,_,first⟩ := List.mem_map.mp pair.1
    obtain ⟨_,_,second⟩ := List.mem_map.mp pair.2
    rw [← first,← second]
    exact ⟨small 0,small 1⟩
  have ntt := NativeGoldNttFullExtension.trace_parents
    (NativeGoldPbsNttLoop.loop_trace (nativeContext ctx prior).front.tables reached.product.front.shape (nativeContext ctx prior).front.fieldFuel
      original.batch (nativeContext ctx prior).front.workerFuel 0
      (NativeGoldKeySwitchWire.nttItems (nativeContext ctx prior).front.input)
      ⟨reached.product.front.input.parent,reached.product.front.input.memory,[]⟩ world)
    sizes.2.1.le sizes.1.le items reached.product.ntt front.transformed
  exact ⟨⟨child,member,index,co,ev,coRoot,evRoot,checked,inHistory,
    NativeTranscriptFraming.of_extension frames (bound.trans (input.trans (ntt.2 child member (by simp))))⟩⟩

/-- Every receipt of a completed batch opening loop of an NTT child starts
from a transcript extending the loop's initial transcript. -/
theorem trace_before {tables : NativeGoldBlockCode.Tables} {query : NativePrefixCodec.Vector NativeGoldPcsWire.Query}
    {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List NativeGoldNttRelationOpenings.Item} {before : NativeGoldNttRelationOpenings.Progress Memory}
    {result : NativeGoldNttRelationOpenings.Result Memory} {log : List Observation}
    (trace : NativeGoldNttRelationOpenings.Trace tables query fieldFuel choose workerFuel world index items before result log)
    (count : query.val.length ≤ 2^21)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) :
    ∀ after, result = .done after → ∀ receipt ∈ after.receipts,
      receipt ∈ before.receipts ∨ Extends before.parent receipt.before := by
  induction trace with
  | done index before => intro after same receipt member; cases same; exact Or.inl member
  | stopped => intro after impossible; cases impossible
  | passed index item rest before after outcome log result later executed advanced tail ih =>
      intro final same receipt member
      obtain ⟨work,completion,next,outcomeAt,accepted,afterAt⟩ := NativeGoldNttRelationOpenings.advance_spec before _ outcome after advanced
      have completed := (congrArg Prod.fst executed).trans outcomeAt
      have bounds := small item (by simp)
      have step : Extends before.parent after.parent := by
        rw [afterAt]
        exact NativeGoldBatchCheckedFrames.accepted_extension
          ((⟨index,item.1.1,query,item.1.2,item.2⟩ : NativeGoldNttRelationOpenings.Call).context tables fieldFuel before.parent)
          choose workerFuel before.memory world work completion completed next accepted bounds.1 bounds.2 count
      rcases ih (fun value inside => small value (List.mem_cons_of_mem item inside)) final same receipt member with old | current
      · rw [afterAt] at old
        rcases List.mem_append.mp old with old | current
        · exact Or.inl old
        · cases List.mem_singleton.mp current
          exact Or.inr (Extends.refl _)
      · exact Or.inr (step.trans current)

/-- Both batch openings of an accepted framed NTT child are in the native
framing domain of the batch verifier. -/
theorem receipt_framed (native : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldNttRelationSampling.Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldNttRelationProgram.program native choose memory) world).run.1 = .verification work (.done progress))
    (width : native.shape.width.val ≤ 4) (polynomial : native.shape.polynomialSize.val ≤ 1024)
    (co : native.coefficients.parameters.width.val ≤ 4 ∧ native.coefficients.parameters.numVariables.val ≤ 21)
    (ev : native.evaluations.parameters.width.val ≤ 4 ∧ native.evaluations.parameters.numVariables.val ≤ 21)
    (framed : Framed native.parent)
    (receipt : NativeGoldNttRelationOpenings.Receipt Memory) (member : receipt ∈ progress.receipts) :
    NativeGoldBatchSourceRisk.Framed (receipt.call.context native.tables native.fieldFuel receipt.before) ∧
      (NativeGoldBatchResponseBinding.payload receipt.call.opening).length < TranscriptFrame.lengthLimit := by
  have origin := NativeGoldNttRelationProgram.program_origin native choose memory world work (.done progress) executed
  have sampling := NativeGoldNttTranscriptExtension.prepared native.tables native.parent native.shape native.coefficients native.evaluations
    native.proof native.fieldFuel world work origin.sampled width polynomial
  have traced := NativeGoldNttRelationOpenings.loop_trace native.tables work.obligations.queries native.fieldFuel choose native.workerFuel 0
    (NativeGoldNttRelationProgram.items native work) ⟨work.compression.parent,memory,[]⟩ world
  have small : ∀ item ∈ NativeGoldNttRelationProgram.items native work,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item inside
    simp only [NativeGoldNttRelationProgram.items,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl
    · exact co
    · exact ev
  have rows : native.shape.width.val ≤ 2^21 := width.trans (by decide +kernel : 4 ≤ 2^21)
  have bounded := (NativeGoldNttCheckedFrames.query_count native choose memory world work (.done progress) executed).le.trans rows
  have domain := (NativeGoldNttCheckedFrames.receipt_domain native choose memory world work progress executed rows co ev receipt member).1
  rcases trace_before traced bounded small progress origin.opened receipt member with impossible | extension
  · cases impossible
  · obtain ⟨frames,bytes,valid⟩ := NativeTranscriptFraming.of_extension framed (sampling.trans extension)
    exact ⟨⟨frames,bytes,valid,domain.1⟩,domain.2⟩

/-- Every batch opening of a link is an accepted run in the history, inside
the framing domain, on a source of the final-coefficient parameter object. -/
theorem member_accepted {slot : ℕ} (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (link : Link ctx world prior reached history slot)
    (receipt : NativeGoldNttRelationOpenings.Receipt Memory) (member : receipt ∈ link.child.completion.receipts) :
    receipt.call.source.parameters = parameters ctx.monomial.accumulator.radix.ntt.bundle ∧
      (NativeGoldBatchResponseBinding.payload receipt.call.opening).length < TranscriptFrame.lengthLimit ∧
      NativeGoldBatchAnySourceRisk.Accepted world history
        (receipt.call.context (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel receipt.before)
        ctx.monomial.accumulator.radix.ntt.batch (nativeContext ctx prior).front.workerFuel receipt.memory receipt.work := by
  have sizes := shape memory work progress computed
  have small := ConstructedGoldPbsProductFrames.bounds ctx prior
  have co : link.context.coefficients.parameters.width.val ≤ 4 ∧ link.context.coefficients.parameters.numVariables.val ≤ 21 := by
    change link.child.call.coefficients.parameters.width.val ≤ 4 ∧ link.child.call.coefficients.parameters.numVariables.val ≤ 21
    rw [link.coefficients]
    exact small 0
  have ev : link.context.evaluations.parameters.width.val ≤ 4 ∧ link.context.evaluations.parameters.numVariables.val ≤ 21 := by
    change link.child.call.evaluations.parameters.width.val ≤ 4 ∧ link.child.call.evaluations.parameters.numVariables.val ≤ 21
    rw [link.evaluations]
    exact small 0
  have facts := NativeGoldNttRelationProgram.initialized link.context ctx.monomial.accumulator.radix.ntt.batch link.child.memory world
    link.child.work link.child.completion link.checked
  have framed := receipt_framed link.context ctx.monomial.accumulator.radix.ntt.batch link.child.memory world link.child.work
    link.child.completion link.checked sizes.2.1.le sizes.1.le co ev link.framed receipt member
  have checked := facts.receipts receipt member
  have named : receipt.call ∈ link.child.completion.receipts.map NativeGoldNttRelationOpenings.Receipt.call :=
    List.mem_map.mpr ⟨receipt,member,rfl⟩
  rw [facts.calls] at named
  simp only [List.mem_cons,List.not_mem_nil,or_false] at named
  refine ⟨?_,framed.2,framed.1,receipt.completion,receipt.after,checked.1,checked.2,(facts.observed receipt member).trans link.observed⟩
  rcases named with same | same
  · rw [same]
    exact link.coefficients
  · rw [same]
    exact link.evaluations

/-- The two batch openings of a link: on the committed sources of the link,
with the common query vector and the compressed folded rows as claims. -/
theorem openings {slot : ℕ} (link : Link ctx world prior reached history slot) :
    ∃ coefficient evaluation : NativeGoldNttRelationOpenings.Receipt Memory,
      coefficient ∈ link.child.completion.receipts ∧ evaluation ∈ link.child.completion.receipts ∧
      coefficient.call.source = link.child.call.coefficients ∧ evaluation.call.source = link.child.call.evaluations ∧
      coefficient.call.query = link.child.work.obligations.queries ∧ evaluation.call.query = link.child.work.obligations.queries ∧
      coefficient.call.value = link.child.work.obligations.coefficients ∧
      evaluation.call.value = link.child.work.obligations.evaluations := by
  obtain ⟨coefficient,coMember,_,coSource,coQuery,coValue,_,_,_⟩ := NativeGoldNttCoefficientReceipt.initialized link.context
    ctx.monomial.accumulator.radix.ntt.batch link.child.memory world link.child.work link.child.completion link.checked
  obtain ⟨evaluation,evMember,_,evSource,evQuery,evValue,_,_,_⟩ := NativeGoldNttCoefficientReceipt.initialized_evaluation link.context
    ctx.monomial.accumulator.radix.ntt.batch link.child.memory world link.child.work link.child.completion link.checked
  exact ⟨coefficient,evaluation,coMember,evMember,coSource,evSource,coQuery,evQuery,coValue,evValue⟩

/-- The natural reading of the cube of an accepted single-opening view on the
final-coefficient parameter object is the candidate table of its source key. -/
theorem table_view {single : NativeGoldPcsExecution.Context} {prepared : NativeGoldPcsWorkers.Prepared}
    {origin : CacheBackedSingleOpening.Origin single} (bundle : Bundle) {dummy : Digest}
    (view : SingleOpeningRectangularAcceptance.View dummy single world prepared history origin)
    (same : single.parameters = parameters bundle) (width : ℕ) :
    natural (NativeGoldSingleSourceMeaning.View.cube view radius) width =
      table bundle dummy history (view.context,single.root) width := by
  unfold table reader
  dsimp only
  rw [NativeGoldSingleSourceMeaning.View.selected_log view]
  exact NativeGoldRelationCandidates.reading_view view (parameters bundle) same (targetOrigin bundle).primitive
    (targetOrigin bundle).capacity radius width

/-- The context digests bound by a link are the hashes of the
final-coefficient parameter object in this world. -/
theorem Link.hashed {slot : ℕ} (link : Link ctx world prior reached history slot) :
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters ctx.monomial.accumulator.radix.ntt.bundle)) world).run.1 =
        some link.child.work.bound.contexts.1 ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters ctx.monomial.accumulator.radix.ntt.bundle)) world).run.1 =
        some link.child.work.bound.contexts.2 := by
  have facts := NativeGoldNttRelationProgram.initialized link.context ctx.monomial.accumulator.radix.ntt.batch link.child.memory world
    link.child.work link.child.completion link.checked
  have bound := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ world link.child.work.bound facts.binding
  have first := bound.2.2.2.1
  have second := bound.2.2.2.2.1
  change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row link.child.call.coefficients.parameters) world).run.1 = _ at first
  change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row link.child.call.evaluations.parameters) world).run.1 = _ at second
  rw [link.coefficients] at first
  rw [link.evaluations] at second
  exact ⟨first,second⟩

/-- A key-product factor opening the evaluation root of a link has the
candidate table of that evaluation source. -/
theorem evaluation_factor {slot factorSlot : ℕ} {dummy : Digest} (link : Link ctx world prior reached history slot)
    (factor : Factor dummy ctx world prior reached history factorSlot)
    (root : factor.receipt.call.source.root = link.child.call.evaluations.root) (width : ℕ) :
    natural (NativeGoldSingleSourceMeaning.View.cube factor.view radius) width = link.ev dummy width := by
  have hashed := factor.view.hashed
  change (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row factor.receipt.call.source.parameters) world).run.1 = _ at hashed
  rw [factor.parameters] at hashed
  have same : factor.view.context = link.child.work.bound.contexts.2 := Option.some.inj (hashed.symm.trans link.hashed.2)
  rw [table_view ctx.monomial.accumulator.radix.ntt.bundle factor.view factor.parameters width]
  unfold Link.ev Link.evaluationKey
  rw [same]
  exact congrArg (fun digest => table ctx.monomial.accumulator.radix.ntt.bundle dummy history (link.child.work.bound.contexts.2,digest) width) root

/-- Factor slot `2*level` opens the evaluation root of link `level`, for a digit level. -/
theorem digit_root {level : ℕ} {dummy : Digest} (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (inside : level < reached.product.front.bound.digits.val)
    (link : Link ctx world prior reached history level) (factor : Factor dummy ctx world prior reached history (2*level)) :
    factor.receipt.call.source.root = link.child.call.evaluations.root := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have assembled := NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ front.assembled
  have keys := (NativeGoldKeySwitchPrefix.initialized (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front).2.2.1
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts _ _ world reached.product.front.bound front.bound
  have keyBound : level < (nativeContext ctx prior).front.input.key.roots.val.length := by rw [counts.2.2.1]; exact inside
  obtain ⟨digitBound,digitValue⟩ := List.getElem?_eq_some_iff.mp link.evaluationRoot
  have keyAt : reached.product.front.keys.val[level]? =
      some ⟨(nativeContext ctx prior).front.input.parameters 2,(nativeContext ctx prior).front.input.key.roots.val[level]⟩ := by
    rw [keys]
    simp only [NativeGoldPbsParameters.publicSources,List.getElem?_map,List.getElem?_eq_getElem keyBound,Option.map_some]
  have digitAt : (NativeGoldKeySwitchWire.evaluations (nativeContext ctx prior).front.input).val[level]? =
      some ⟨(nativeContext ctx prior).front.input.parameters 1,(nativeContext ctx prior).front.input.proof.evaluations.val[level]⟩ := by
    simp only [NativeGoldKeySwitchWire.evaluations,NativeGoldPbsParameters.publicSources,List.getElem?_map,
      List.getElem?_eq_getElem digitBound,Option.map_some]
  have slots := NativeGoldKeySwitchNttHistory.product_digit_key_sources _ _ _ _ assembled.2.1 level inside _ _ digitAt keyAt
  have opened := Option.some.inj (factor.source.symm.trans slots.1)
  rw [opened]
  exact digitValue

/-- Factor slot `2*digits` opens the evaluation root of the last link. -/
theorem result_root {dummy : Digest} (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (link : Link ctx world prior reached history reached.product.front.bound.digits.val)
    (factor : Factor dummy ctx world prior reached history (2*reached.product.front.bound.digits.val)) :
    factor.receipt.call.source.root = link.child.call.evaluations.root := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have assembled := NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ front.assembled
  have preflight := (NativeGoldRelationAccepted.source_origin reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress front.verified).1
  have count := ((NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp preflight).2.2.1
  rw [NativeGoldKeySwitchWire.productShape_count _ _ _ assembled.1] at count
  obtain ⟨digitBound,digitValue⟩ := List.getElem?_eq_some_iff.mp link.evaluationRoot
  have digitAt : (NativeGoldKeySwitchWire.evaluations (nativeContext ctx prior).front.input).val[reached.product.front.bound.digits.val]? =
      some ⟨(nativeContext ctx prior).front.input.parameters 1,
        (nativeContext ctx prior).front.input.proof.evaluations.val[reached.product.front.bound.digits.val]⟩ := by
    simp only [NativeGoldKeySwitchWire.evaluations,NativeGoldPbsParameters.publicSources,List.getElem?_map,
      List.getElem?_eq_getElem digitBound,Option.map_some]
  have last := NativeGoldKeySwitchNttHistory.product_final_source _ _ _ _ assembled.2.1 _ digitAt
  rw [count,Nat.add_sub_cancel] at last
  have opened := Option.some.inj (factor.source.symm.trans last)
  rw [opened]
  exact digitValue

/-- The coefficient source of the last link is the source of the final
extraction: its candidate table is the natural reading of the extraction candidate. -/
theorem coefficient_extraction {dummy : Digest} (memory : Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (link : Link ctx world prior reached history reached.product.front.bound.digits.val)
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy ctx world prior reached work prepared history) (width : ℕ) :
    natural (candidate dummy ctx memory world prior reached work progress computed view radius) width = link.co dummy width := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have facts := NativeGoldKeySwitchExtraction.initialized (NativeGoldKeySwitchProgram.extractionContext (nativeContext ctx prior) reached)
    single reached.completed.batches.memory world work progress native.extraction
  have root : work.terminal.source.root = link.child.call.coefficients.root :=
    Option.some.inj (facts.2.2.2.1.symm.trans link.coefficientRoot)
  have hashed := view.hashed
  have same : view.context = link.child.work.bound.contexts.1 := Option.some.inj (hashed.symm.trans link.hashed.1)
  unfold candidate
  refine (NativeGoldRelationCandidates.natural_reindex _ (NativeGoldSingleSourceMeaning.View.cube view radius) width).trans ?_
  rw [table_view ctx.monomial.accumulator.radix.ntt.bundle view rfl width]
  unfold Link.co Link.coefficientKey
  rw [same]
  exact congrArg (fun digest => table ctx.monomial.accumulator.radix.ntt.bundle dummy history (link.child.work.bound.contexts.1,digest) width) root

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttLinks
