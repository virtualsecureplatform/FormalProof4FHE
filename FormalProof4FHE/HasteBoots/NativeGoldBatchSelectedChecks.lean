module
public import FormalProof4FHE.HasteBoots.NativeGoldBatchSelectedWord
public import FormalProof4FHE.HasteBoots.AdaptiveTwoOpeningColumns
@[expose] public section

/-! Every accepted native random/group check uses the earlier selected
source and one shared ordered draw vector. All original finishing claims
are retained. The false-claim disagreement reduction, full Fiat–Shamir
composition and physical attacker-work bound remain separate obligations. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldBatchSelectedChecks
open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeGoldBatchPcsProgram (Context Prepared Scheduler)
open NativeGoldBlockCode (Tables logSize)
open NativeGoldBatchRectangularData (Group Query groupOf left right messages testMessages claimed)
open NativeGoldBatchLinearEquations (Frozen)
open NativeGoldBatchSelectedSource (log)
open NativeGoldBatchSelectedWord (word)
open NativeGoldBatchFieldInputView (View)
open NativeMerkleShapeFamily (height tag)
open NativeGoldColumnAuthentication (encoding)
open OracleProgram (run)
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

theorem accepted_checks {Memory : Type} (dummy : Digest) (ctx : Context) (world : World) (work : Prepared)
    (tables : Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot) (2^(logSize ctx.parameters.code+1)))
    (choose : Scheduler Memory) (fuel : ℕ) (memory : Memory)
    (before after : List Observation) (field : View)
    (parsed : NativeGoldBatchFieldInputView.parse (NativeGoldBatchRandomLaw.phase work).pending.input = some field)
    (offset : ℕ) (values : Input) (positive : values ≠ [])
    (accepted : NativeGoldBatchAnySourceRisk.Accepted world
      (before++ .output (NativeGoldBatchRandomLaw.phase work).pending.input offset values :: after) ctx choose fuel memory work)
    (truthful : ObservationReplay.Agrees world (before++ .output (NativeGoldBatchRandomLaw.phase work).pending.input offset values :: after))
    (noDisagreement : ¬CheckpointAvailability.Disagreement encoding dummy NativeMerkleShapeFamily.shape
      (NativeGoldBatchFamilyAvailability.reconstructed dummy (before++ .output (NativeGoldBatchRandomLaw.phase work).pending.input offset values :: after))) :
    ∃ (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
      (draw : Fin ctx.parameters.queries.val → Fin (2^(logSize ctx.parameters.code))),
      NativeGoldPcsDraws.typed (logSize ctx.parameters.code) ctx.parameters.queries.val work.sample.draws = some draw ∧
      (List.ofFn draw).map Fin.val = work.sample.draws ∧
      RectangularMatrixOpeningKernel.Checks (m := ctx.parameters.code.messageBlocks.val) (NativeGoldBatchResponseMeaning.Domain ctx primitive)
        (word dummy field.data.context ctx.root ctx (log dummy before field)) (NativeGoldBatchRecoveredMatrix.random ctx work.state) (testMessages ctx work) draw ∧
      (∀ test : Group ctx work × Fin ctx.parameters.width.val, ColumnOpening.Agrees
        (StructuredOpening.combine (RectangularBatchOpeningKernel.weights (left ctx world work prepared) test)
          (word dummy field.data.context ctx.root ctx (log dummy before field)))
        (BlockEncoder.encode (NativeGoldBatchResponseMeaning.Domain ctx primitive)
          (RowLayout.padded (m := ctx.parameters.code.messageBlocks.val) (b := ctx.parameters.code.blockWidth.val) (messages ctx work test.1 test.2))) draw) ∧
      ∀ query : Query work, claimed ctx work query = RectangularBatchOpeningKernel.finishMessage
        (groupOf ctx work) (right ctx world work prepared) (messages ctx work) query := by
  obtain ⟨requests,_,computed,_,checks⟩ := NativeGoldBatchSelectedSource.accepted_selected dummy ctx world work choose fuel memory
    before after field parsed offset values positive accepted truthful noDisagreement
  obtain ⟨_,completion,next,executed,status,_⟩ := accepted
  have prepared := (NativeGoldBatchPcsProgram.completed_origin ctx choose fuel memory world work completion executed).prepared
  have layout := NativeGoldBatchResponseMeaning.prepared_layout ctx world work prepared tables message block blowup constructed
  have sameHeight : height (tag field.data.context work) = logSize ctx.parameters.code :=
    (NativeMerkleShapeFamily.tag_height field.data.context ctx world work prepared).trans layout.2.2.2
  have spec := NativeGoldBatchRawRequests.prepare_spec height (tag field.data.context work) work requests computed
  have combinations : ∀ entry ∈ requests, ∃ bound : entry.2.position.val < 2^(logSize ctx.parameters.code),
      ∀ response ∈ work.groups, ∀ lane : Fin work.width,
        StructuredOpening.combine (NativeGoldBatchLinearEquations.Weights work work.random lane)
          (NativeGoldBatchLinearEquations.Word ctx work (Frozen dummy field.data.context work (log dummy before field))) ⟨entry.2.position.val,bound⟩ =
          NativeGoldBatchResponseMeaning.Lane ctx work work.test lane.val ⟨entry.2.position.val,bound⟩ ∧
        StructuredOpening.combine (NativeGoldBatchLinearEquations.Weights work response.1 lane)
          (NativeGoldBatchLinearEquations.Word ctx work (Frozen dummy field.data.context work (log dummy before field))) ⟨entry.2.position.val,bound⟩ =
          NativeGoldBatchResponseMeaning.Lane ctx work response.2 lane.val ⟨entry.2.position.val,bound⟩ := by
    intro entry member
    obtain ⟨inside,leaf,siblings,_,same⟩ := NativeGoldRawRequests.fromJob_spec height (tag field.data.context work) work.root entry.1 entry.2 (spec.2 entry member)
    have bounded : entry.2.position.val < 2^(logSize ctx.parameters.code) := by rw [same]; simpa only [sameHeight] using inside
    refine ⟨bounded,?_⟩
    apply NativeGoldBatchLinearEquations.column_equations ctx world work prepared tables message block blowup constructed requests
      (Frozen dummy field.data.context work (log dummy before field)) ⟨entry.2.position.val,bounded⟩
    have equations := (checks entry member).2
    have frozen : Frozen dummy field.data.context work (log dummy before field) entry.2.position.val =
        NativeGoldRawAvailability.frozenValue dummy height entry.2.tag ⟨entry.2.root,log dummy before field⟩ entry.2.position := by
      rw [same]
      unfold Frozen
      congr 1
      apply Fin.ext
      exact Nat.mod_eq_of_lt inside
    rw [frozen]
    exact equations
  obtain ⟨draw,typed,ordered,_⟩ := NativeGoldBatchDraws.prepared_typed ctx world work prepared tables message block blowup constructed
  obtain ⟨random,groups⟩ := NativeGoldBatchOrderedChecks.requests_agree ctx world work prepared field.data.context requests computed draw ordered _ combinations
  have rectangular := NativeGoldBatchRectangularChecks.checks ctx world work prepared tables message block blowup constructed primitive
    (Frozen dummy field.data.context work (log dummy before field)) draw random groups
  rw [NativeGoldBatchSelectedWord.prepared_word dummy field.data.context ctx world work prepared tables message block blowup constructed,
    NativeGoldBatchRecoveredMatrix.prepared_random ctx world work prepared] at rectangular
  exact ⟨prepared,draw,typed,ordered,rectangular.1,rectangular.2,
    NativeGoldBatchRectangularData.accepted_claim ctx world work prepared choose fuel memory completion executed next status⟩
/-- The native random lanes and original query groups all agree on the
same ordered columns, with the exact padded messages as coded responses. -/
theorem avoids_disagreements (ctx : Context) (world : World) (work : Prepared)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    [NeZero ctx.parameters.code.blockWidth.val]
    (primitive : IsPrimitiveRoot (NativeFieldRepresentation.goldValue ctx.parameters.code.domainRoot)
      (2^(logSize ctx.parameters.code+1)))
    (raw : Fin (2^(logSize ctx.parameters.code)) →
      (Fin (2^ctx.parameters.leftVariables.val) × Fin ctx.parameters.width.val) →
      Fin ctx.parameters.code.blockWidth.val → NativeFields.Goldilocks)
    (draw : Fin ctx.parameters.queries.val → Fin (2^(logSize ctx.parameters.code)))
    (random : RectangularMatrixOpeningKernel.Checks (m := ctx.parameters.code.messageBlocks.val)
      (NativeGoldBatchResponseMeaning.Domain ctx primitive) raw
      (NativeGoldBatchRecoveredMatrix.random ctx work.state) (testMessages ctx work) draw)
    (groups : ∀ test : Group ctx work × Fin ctx.parameters.width.val, ColumnOpening.Agrees
      (StructuredOpening.combine (RectangularBatchOpeningKernel.weights (left ctx world work prepared) test) raw)
      (BlockEncoder.encode (NativeGoldBatchResponseMeaning.Domain ctx primitive)
        (RowLayout.padded (m := ctx.parameters.code.messageBlocks.val) (b := ctx.parameters.code.blockWidth.val)
          (messages ctx work test.1 test.2))) draw) :
    let domain := NativeGoldBatchResponseMeaning.Domain ctx primitive
    let C := BlockCode.code domain ctx.parameters.code.messageBlocks.val ctx.parameters.code.blockWidth.val
    let weight := Sum.elim (NativeGoldBatchRecoveredMatrix.random ctx work.state)
      (RectangularBatchOpeningKernel.weights (left ctx world work prepared))
    let message := Sum.elim (testMessages ctx work) (fun test : Group ctx work × Fin ctx.parameters.width.val =>
      messages ctx work test.1 test.2)
    let response := fun test => (⟨BlockEncoder.encode domain (RowLayout.padded (message test)),
      BlockEncoder.encode_mem_code domain _⟩ : C)
    ∀ i, draw i ∉ AdaptiveTwoOpeningColumns.disagreementColumns C (fun r j => raw j r) weight response := by
  dsimp only
  intro i bad
  simp only [AdaptiveTwoOpeningColumns.disagreementColumns, Finset.mem_filter, Finset.mem_univ,
    true_and] at bad
  obtain ⟨test, fails⟩ := bad
  cases test with
  | inl lane => exact fails (random lane i)
  | inr test => exact fails (groups test i)

/-- The actual random and structured rows used by a prepared batch. -/
def checkWeights (ctx : Context) (world : World) (work : Prepared)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work) :=
  Sum.elim (NativeGoldBatchRecoveredMatrix.random ctx work.state)
    (RectangularBatchOpeningKernel.weights (left ctx world work prepared))

theorem checkWeights_rank_le (ctx : Context) (world : World) (work : Prepared)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work) :
    Module.finrank NativeFields.Goldilocks
        (Submodule.span NativeFields.Goldilocks (Set.range (checkWeights ctx world work prepared))) ≤
      ctx.parameters.width.val * (1 + ctx.queries.val.length) := by
  have injective : Function.Injective (NativeGoldBatchRectangularData.owner ctx work) := by
    intro a b equal
    have atGroup := congrArg (groupOf ctx work) equal
    simpa only [NativeGoldBatchRectangularData.owner_group] using atGroup
  have groups := Fintype.card_le_of_injective _ injective
  simp only [Fintype.card_fin] at groups
  have binding := (NativeGoldBatchPcsProgram.prepared_binding ctx world work prepared).2.2.1
  rw [binding] at groups
  apply (finrank_range_le_card (R := NativeFields.Goldilocks) (checkWeights ctx world work prepared)).trans
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, NativeGoldBatchRectangularData.Group]
  rw [binding, Nat.mul_add, Nat.mul_one, Nat.mul_comm ctx.parameters.width.val ctx.queries.val.length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ groups) _

/-- At the native final-source dimensions the coefficient batch cannot
determine every linear response on its 64 source rows. -/
theorem finalSource_span_proper (ctx : Context) (world : World) (work : Prepared)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (width : ctx.parameters.width.val = 4) (split : ctx.parameters.leftVariables.val = 4)
    (queries : ctx.queries.val.length ≤ 4) :
    Submodule.span NativeFields.Goldilocks (Set.range (checkWeights ctx world work prepared)) ≠ ⊤ := by
  intro all
  have bound := checkWeights_rank_le ctx world work prepared
  rw [all, finrank_top, Module.finrank_pi] at bound
  have count : Fintype.card (Fin (2 ^ ctx.parameters.leftVariables.val) × Fin ctx.parameters.width.val) = 64 := by
    simp [split, width]
  change Fintype.card (Fin (2 ^ ctx.parameters.leftVariables.val) × Fin ctx.parameters.width.val) ≤ _ at bound
  rw [count, width] at bound
  omega

open ProbabilityTheory OracleComp in
/-- A fresh uniform row falls in the earlier native batch span with
probability at most the ratio of its dimension-20 size to the row space. -/
theorem finalSource_uniform_span (ctx : Context) (world : World) (work : Prepared)
    (prepared : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (width : ctx.parameters.width.val = 4) (split : ctx.parameters.leftVariables.val = 4)
    (queries : ctx.queries.val.length ≤ 4)
    [SampleableType (NativeGoldBatchRectangularWeights.Row ctx → NativeFields.Goldilocks)] :
    Pr{let row ← $ᵗ (NativeGoldBatchRectangularWeights.Row ctx → NativeFields.Goldilocks)}[
      row ∈ Submodule.span NativeFields.Goldilocks (Set.range (checkWeights ctx world work prepared))] ≤
      (NativeFields.goldilocksModulus : ENNReal)^20 / (NativeFields.goldilocksModulus : ENNReal)^64 := by
  classical
  let p := Submodule.span NativeFields.Goldilocks (Set.range (checkWeights ctx world work prepared))
  have rank : Module.finrank NativeFields.Goldilocks p ≤ 20 := by
    have bound := checkWeights_rank_le ctx world work prepared
    exact bound.trans (by rw [width]; omega)
  let : Fintype p := Fintype.ofFinite p
  have numerator : (Finset.univ.filter (fun x => x ∈ p)).card ≤ NativeFields.goldilocksModulus^20 := by
    have count : (Finset.univ.filter (fun x => x ∈ p)).card = Fintype.card p := by
      rw [← Fintype.card_subtype]
    rw [count, Module.card_eq_pow_finrank (K := NativeFields.Goldilocks), NativeFields.goldilocks_card]
    exact Nat.pow_le_pow_right (by decide +kernel) rank
  have rows : Fintype.card (NativeGoldBatchRectangularWeights.Row ctx) = 64 := by
    change Fintype.card (Fin (2 ^ ctx.parameters.leftVariables.val) × Fin ctx.parameters.width.val) = 64
    simp [width, split]
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fun, rows, NativeFields.goldilocks_card]
  simp only [Nat.cast_pow]
  exact ENNReal.div_le_div_right (by exact_mod_cast numerator) _

end
end FormalProof4FHE.HasteBoots.NativeGoldBatchSelectedChecks
