module
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionKernel
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram
public import FormalProof4FHE.HasteBoots.ProgramSourceReadCut
@[expose] public section

/-! Exposure of the compression miss of an accepted native NTT link. If an
accepted link run inside a program has a compression miss of some received
folded polynomial against the fold of the table read from the full program
history, then some compression round has a kernel witness at the first
positive read of its stream, unless the program hits the receipt coverage or
collision event. The validated shape gives the full cube `2^cv*w = 2^L`; the
source keys of the binding frame are direct mentions of every compression
request input, so the owner logs selected by the full history are those
selected before the first read.

Claimed: `compression_event` for a framed parent, width at most 4 and
polynomial size at most 1024, for any `rounds`, `lanes` and `roundRate`
bounding the compression rounds, the width and `((2*width-1)/q)^width` of the
link, and its calibrated instance `compression_event_production` (width 4,
polynomial size 1024). Not claimed: any probability bound (see
`NativeGoldNttCompressionKernel.conditional`), or anything about the row event
of the link. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttCompressionExposure
open NativeGoldNttCompressionKernel (Reader Hazard key received delta)
open NativeGoldNttCompressionLayout (phase layout suffix bindingFrame)
open NativeGoldNttRelationWire (Shape coefficientVariables rowVariables validate powerOfTwo)
open NativeGoldNttRelationSampling (Prepared Compression)
open NativeGoldNttLinkEvents (LinkCompressionMiss cells proposed sourceRows points)
open NativeGoldTailSource (fold step)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored)
open NativeCanonicalLookupWire (Source)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open NativeFields (Goldilocks goldilocksModulus)
open NativeTranscript (Observation)
open NativeTranscriptFraming (Framed)
open TranscriptFrame (Frame)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

/-- The packed cells of a polynomial of a validated shape fill the cube of
the compression query. -/
theorem shape_size (shape : Shape) (parameters : Parameters Stored) (valid : validate shape parameters = true) :
    2^coefficientVariables shape*shape.width.val = 2^(NativeGoldNttRelationWire.log shape.polynomialSize.val) := by
  simp only [validate,powerOfTwo,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨_,_,width⟩,_,polynomial⟩,ordered⟩,_⟩,_⟩ := valid
  unfold coefficientVariables
  generalize NativeGoldNttRelationWire.log shape.polynomialSize.val = total at polynomial ⊢
  generalize NativeGoldNttRelationWire.log shape.width.val = lanes at width
  rw [polynomial,width] at ordered ⊢
  have le : lanes ≤ total := (Nat.pow_le_pow_iff_right (by norm_num)).mp ordered
  have exact : NativeGoldNttRelationWire.log (2^(total-lanes)) = total-lanes := by
    unfold NativeGoldNttRelationWire.log
    rw [Nat.size_pow]
    omega
  rw [Nat.pow_div le (by norm_num),exact,← pow_add,Nat.sub_add_cancel le]

theorem mentions_member (frames : List Frame) (frame : Frame) (member : frame ∈ frames) (sources : List Source)
    (recognized : NativeRootInputView.frameSources frame = some sources) :
    sources ⊆ NativeRootInputView.mentions frames := by
  induction frames with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact (NativeRootInputView.head_sources frame tail sources recognized).subset
    · intro source inside
      unfold NativeRootInputView.mentions
      exact List.mem_append_right _ (ih later inside)

/-- The kernel difference is the folded difference of the link event. -/
theorem delta_eq (read : Reader) (side : Bool) (shape : Shape) (contexts : Digest × Digest) (coRoot evRoot : Digest)
    (history : List Observation) (proof : NativeGoldNttRelationWire.Proof) (values : List GoldWord)
    (front : List NativeGoldCoefficientsQuery.Pair) (row : Fin shape.width.val) :
    delta read side shape (key side contexts coRoot evRoot)
        (SourceHistoryOwnerLog.selected history (key side contexts coRoot evRoot).1 (key side contexts coRoot evRoot).2)
        (received side proof) values front row.val =
      fold shape.width.val front
        (cells (NativeGoldNttRelationWire.log shape.polynomialSize.val) shape.width.val
            (proposed (NativeGoldNttRelationWire.log shape.polynomialSize.val)
              (((if side then proof.evaluations.val.map (fun row => row.val)
                else proof.coefficients.val.map (fun row => row.val))[row.val]?).getD [])) -
          cells (NativeGoldNttRelationWire.log shape.polynomialSize.val) shape.width.val
            (NTTRowCheck.fold (points shape.width.val (rowVariables shape) values row)
              (sourceRows (NativeGoldNttRelationWire.log shape.polynomialSize.val) (rowVariables shape)
                (if side then read true (contexts.2,evRoot) (SourceHistoryOwnerLog.selected history contexts.2 evRoot)
                    shape.width.val
                  else read false (contexts.1,coRoot) (SourceHistoryOwnerLog.selected history contexts.1 coRoot)
                    shape.width.val)))) := by
  cases side <;> rfl

/-- A compression miss of an accepted link is a kernel hazard at the first
read of one of its compression streams, outside the receipt events. -/
theorem compression_event {A Memory : Type} (dummy : Digest) (outer : Program A)
    (ctx : NativeGoldNttRelationProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.2.Sublist (run outer world).run.2)
    (framed : Framed ctx.parent) (width : ctx.shape.width.val ≤ 4) (polynomial : ctx.shape.polynomialSize.val ≤ 1024)
    (read : Reader) (rounds lanes : ℕ) (roundRate : ENNReal)
    (inRange : coefficientVariables ctx.shape ≤ rounds) (inLanes : ctx.shape.width.val ≤ lanes)
    (charge : (((2*ctx.shape.width.val-1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^ctx.shape.width.val ≤ roundRate)
    (miss : LinkCompressionMiss (NativeGoldNttRelationWire.log ctx.shape.polynomialSize.val) (rowVariables ctx.shape)
      work.compression.pairs
      (read false (work.bound.contexts.1,ctx.coefficients.root)
        (SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.contexts.1 ctx.coefficients.root)
        ctx.shape.width.val)
      (read true (work.bound.contexts.2,ctx.evaluations.root)
        (SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.contexts.2 ctx.evaluations.root)
        ctx.shape.width.val)
      (points ctx.shape.width.val (rowVariables ctx.shape) work.rows.values)
      (ctx.proof.coefficients.val.map (fun row => row.val)) (ctx.proof.evaluations.val.map (fun row => row.val))) :
    (∃ position, Hazard outer read rounds lanes roundRate position world) ∨
      ProgramReceiptCoverage.Bad outer world ∨ ProgramReceiptCollision.Bad outer world := by
  by_cases coverage : ProgramReceiptCoverage.Bad outer world
  · exact Or.inr (Or.inl coverage)
  by_cases collision : ProgramReceiptCollision.Bad outer world
  · exact Or.inr (Or.inr collision)
  left
  have facts := NativeGoldNttRelationProgram.initialized ctx choose memory world work progress computed
  have sampled : (run (NativeGoldNttRelationSampling.program ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations
      ctx.proof ctx.fieldFuel) world).run.1 = .prepared work := facts.origin.sampled
  have history : (run (NativeGoldNttRelationSampling.program ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations
      ctx.proof ctx.fieldFuel) world).run.2.Sublist (run outer world).run.2 := by
    apply List.Sublist.trans ?_ observed
    rw [facts.origin.log]
    exact List.sublist_append_left _ _
  have arranged := layout ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  have original := NativeGoldNttRelationWire.binding_origin ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations
    world work.bound facts.binding
  have size := shape_size ctx.shape ctx.coefficients.parameters original.1
  have pairsLength : work.compression.pairs.length = coefficientVariables ctx.shape := by
    rw [Compression.pairs,List.length_map,facts.compressionCount]
  obtain ⟨row,side,missed⟩ := miss
  obtain ⟨index,pair,pairAt,⟨cell,inside,nonzero⟩,vanishes⟩ := NativeGoldNttCompressionRounds.round_difference _ _ _ _ _
    (by rw [pairsLength]; exact size) missed
  rw [pairsLength] at inside vanishes
  have located := pairAt
  rw [Compression.pairs,List.getElem?_map] at located
  obtain ⟨entry,entryAt,second⟩ := Option.map_eq_some_iff.mp located
  obtain ⟨_,count,checked,drawn,input⟩ := arranged.entries index entry entryAt
  have countValue : entry.1.request.count.val = ctx.shape.width.val := by rw [count]
  have positive : entry.1.request.count.val ≠ 0 := by
    rw [countValue]
    exact Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) row.isLt)
  obtain ⟨first⟩ := NativeFieldCollectorLogs.first outer (NativeFieldCollectorLogs.mono drawn.source history) drawn.complete
    positive (by decide +kernel)
  obtain ⟨frames,bytes,valid⟩ := framed
  have added := NativeGoldNttCompressionLayout.suffix_valid ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations
    ctx.proof ctx.fieldFuel world work sampled width polynomial index
  have mentioned : key side work.bound.contexts ctx.coefficients.root ctx.evaluations.root ∈
      NativeParentLedger.direct (phase entry.1.request).pending.input := by
    have raw := NativeRootInputView.raw_complete (frames ++ suffix world ctx.shape ctx.coefficients ctx.evaluations ctx.proof
      work index) (fun frame member => (List.mem_append.mp member).elim (valid frame) (added frame))
    rw [NativeGoldNttCompressionLayout.encodeMany_append,← bytes,← input] at raw
    simp only [NativeParentLedger.direct,raw,Option.getD_some]
    apply mentions_member _ (bindingFrame ctx.shape work.bound.root work.bound.contexts ctx.coefficients ctx.evaluations)
      (List.mem_append_right _ List.mem_cons_self) _
      (NativeGoldNttTranscriptExtension.binding_frame_sources ctx.shape work.bound.root work.bound.contexts ctx.coefficients
        ctx.evaluations)
    cases side <;> simp [key]
  have frozen : SourceHistoryOwnerLog.selected (run outer world).run.2
      (key side work.bound.contexts ctx.coefficients.root ctx.evaluations.root).1
      (key side work.bound.contexts ctx.coefficients.root ctx.evaluations.root).2 =
      SourceHistoryOwnerLog.selected (runPrefix first.position outer world).run.2
        (key side work.bound.contexts ctx.coefficients.root ctx.evaluations.root).1
        (key side work.bound.contexts ctx.coefficients.root ctx.evaluations.root).2 :=
    ProgramSourceReadCut.resolved dummy first _ (by
      rw [← ProgramSourceReadCut.sourceKeys_eq_native]
      exact (ProgramSourceReadCut.direct_sourceKeys _ _).subset mentioned)
  have same := delta_eq read side ctx.shape work.bound.contexts ctx.coefficients.root ctx.evaluations.root
    (run outer world).run.2 ctx.proof work.rows.values (work.compression.pairs.take index) row
  rw [frozen] at same
  subst second
  exact ⟨first.position,index,row.val,side,⟨{
    tables := ctx.tables
    parent := ctx.parent
    shape := ctx.shape
    co := ctx.coefficients
    ev := ctx.evaluations
    proof := ctx.proof
    fuel := ctx.fieldFuel
    work := work
    sampled := sampled
    history := history
    framed := ⟨frames,bytes,valid⟩
    width := width
    polynomialSize := polynomial
    inRange := inRange
    inLanes := inLanes
    rowBound := row.isLt
    charge := charge
    entry := entry
    atRound := entryAt
    first := first
    atPosition := rfl
    nonzero := ⟨cell,inside,by rw [same]; exact nonzero⟩
    vanishes := by rw [same]; exact vanishes
    safe := coverage
    collisionSafe := collision }⟩⟩

/-- The calibrated link (width 4, polynomial size 1024): eight compression
rounds, four rows and the calibrated per-round rate. -/
theorem compression_event_production {A Memory : Type} (dummy : Digest) (outer : Program A)
    (ctx : NativeGoldNttRelationProgram.Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.2.Sublist (run outer world).run.2)
    (framed : Framed ctx.parent) (width : ctx.shape.width.val = 4) (polynomial : ctx.shape.polynomialSize.val = 1024)
    (read : Reader)
    (miss : LinkCompressionMiss (NativeGoldNttRelationWire.log ctx.shape.polynomialSize.val) (rowVariables ctx.shape)
      work.compression.pairs
      (read false (work.bound.contexts.1,ctx.coefficients.root)
        (SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.contexts.1 ctx.coefficients.root)
        ctx.shape.width.val)
      (read true (work.bound.contexts.2,ctx.evaluations.root)
        (SourceHistoryOwnerLog.selected (run outer world).run.2 work.bound.contexts.2 ctx.evaluations.root)
        ctx.shape.width.val)
      (points ctx.shape.width.val (rowVariables ctx.shape) work.rows.values)
      (ctx.proof.coefficients.val.map (fun row => row.val)) (ctx.proof.evaluations.val.map (fun row => row.val))) :
    (∃ position, Hazard outer read 8 4 NativeGoldNttCompressionKernel.productionRoundRate position world) ∨
      ProgramReceiptCoverage.Bad outer world ∨ ProgramReceiptCollision.Bad outer world := by
  have rounds : coefficientVariables ctx.shape ≤ 8 := by
    unfold coefficientVariables
    rw [width,polynomial]
    decide +kernel
  have charge : (((2*ctx.shape.width.val-1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^ctx.shape.width.val ≤
      NativeGoldNttCompressionKernel.productionRoundRate := by
    rw [width]
    exact le_rfl
  exact compression_event dummy outer ctx choose memory world work progress computed observed framed width.le polynomial.le
    read 8 4 _ rounds width.le charge miss

end
end FormalProof4FHE.HasteBoots.NativeGoldNttCompressionExposure
