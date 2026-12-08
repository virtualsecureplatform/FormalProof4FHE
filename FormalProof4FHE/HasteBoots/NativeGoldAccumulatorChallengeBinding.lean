module
import all Init.Data.String.Defs
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChallengeLayout
public import FormalProof4FHE.HasteBoots.NativeGoldVectorEventLaw
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionFixation
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorTranscriptExtension
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChallengeBinding
open NativeGoldAccumulatorChallengeLayout (laneLabel chain)
open NativeGoldNttCompressionLayout (header block encodeMany_append blocks_length blocks_receipts)
open NativeGoldAccumulatorProgram (Context Prepared program program_origin)
open NativeGoldNttRelationSampling (Draw)
open NativeGoldCoefficientsQuery (Pair)
open TranscriptFrame (Frame encodeMany Valid)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- An indexed challenge of a framed accumulator verification. -/
structure At (Memory : Type) (index : ℕ) where
  ctx : Context
  choose : NativeGoldBatchPcsProgram.Scheduler Memory
  memory : Memory
  world : World
  work : Prepared
  result : NativeGoldNttRelationOpenings.Result Memory
  verified : (run (program ctx choose memory) world).run.1 = .verification work result
  framed : NativeTranscriptFraming.Framed ctx.parent
  small : ctx.shape.polynomialSize.val ≤ 1024
  width : work.queries.bound.first.parameters.width.val = 4
  entry : Draw × Pair
  found : work.queries.compression.entries[index]? = some entry

variable {M N : Type} {i : ℕ}

def At.binding (a : At M i) : Frame :=
  ⟨1, NativeTranscript.utf8 "packed accumulator canonical linkage v1",
    NativeGoldAccumulatorWire.payload a.ctx.shape a.ctx.initial a.ctx.final a.work.queries.bound.keys⟩

def At.previous (a : At M i) := a.work.queries.compression.entries.take i

def At.frames (a : At M i) : List Frame :=
  a.binding :: (a.previous.flatMap (block a.world laneLabel 4) ++ header laneLabel 4)

theorem At.previous_length (a : At M i) : a.previous.length = i := by
  exact List.length_take_of_le (List.getElem?_eq_some_iff.mp a.found).1.le

theorem At.layout (a : At M i) :
    a.entry.1.state.phase.pending.input = a.ctx.parent.input ++ encodeMany a.frames ∧
      ∀ f ∈ a.frames, Valid f := by
  have origin := program_origin a.ctx a.choose a.memory a.world a.work a.result a.verified
  obtain ⟨binding,valid⟩ := NativeGoldAccumulatorTranscriptExtension.binding_frame a.ctx a.world _ origin.bound a.small
  have trace := NativeGoldAccumulatorSampling.compress_trace a.work.queries.bound.first.parameters.width a.ctx.fieldFuel
    a.work.queries.bound.first.parameters.numVariables.val ⟨a.work.queries.bound.parent,[]⟩ a.world
  obtain ⟨entries,same,_,facts⟩ := chain trace a.work.queries.compression origin.sampled
  simp only [List.nil_append] at same
  rw [← same] at facts
  obtain ⟨label,count,checked,input,_⟩ := facts i a.entry a.found
  have draw := NativeGoldNttCompressionLayout.drawn _ _ _ checked.1
  have fits : laneLabel.length < TranscriptFrame.lengthLimit := by decide +kernel
  constructor
  · rw [draw.pending, NativeGoldNttCompressionLayout.pending_input,input,label,count,a.width,binding]
    change (_ ++ TranscriptFrame.encode a.binding ++ _) ++ _ = _
    simp only [At.frames, At.previous, encodeMany, encodeMany_append, List.append_assoc]
  · intro f member
    simp only [At.frames,List.mem_cons,List.mem_append,List.mem_flatMap,block,List.not_mem_nil,or_false] at member
    rcases member with rfl | ⟨entry,inside,old | rfl⟩ | old
    · exact valid
    · exact NativeGoldNttCompressionLayout.header_valid _ _ fits _ old
    · obtain ⟨j,located⟩ := List.getElem?_of_mem (List.mem_of_mem_take inside)
      obtain ⟨entryLabel,_,check,_,_⟩ := facts j entry located
      exact NativeGoldNttCompressionLayout.receipt_valid
        (NativeGoldNttCompressionLayout.drawn _ _ _ check.1) (by rw [entryLabel]; exact fits)
    · exact NativeGoldNttCompressionLayout.header_valid _ _ fits _ old

/-- Equal stream keys at the same position fix both endpoint rows, the
ordered context/root pairs and every earlier receipt, across runs and worlds. -/
theorem same_key (a : At M i) (b : At N i)
    (equal : a.entry.1.state.phase.pending.input = b.entry.1.state.phase.pending.input) :
    a.ctx.shape = b.ctx.shape ∧ a.ctx.initial = b.ctx.initial ∧ a.ctx.final = b.ctx.final ∧
    a.work.queries.bound.keys = b.work.queries.bound.keys ∧
    a.previous.map (fun e => ReceiptFrameView.frame a.world e.1.state.phase) =
      b.previous.map (fun e => ReceiptFrameView.frame b.world e.1.state.phase) := by
  obtain ⟨left,lb,lv⟩ := a.framed
  obtain ⟨right,rb,rv⟩ := b.framed
  obtain ⟨la,validA⟩ := a.layout
  obtain ⟨ra,validB⟩ := b.layout
  rw [la,ra,lb,rb,←encodeMany_append,←encodeMany_append] at equal
  have whole := TranscriptFrame.encodeMany_injective _ _
    (fun f h => (List.mem_append.mp h).elim (lv f) (validA f))
    (fun f h => (List.mem_append.mp h).elim (rv f) (validB f)) equal
  have suffix := (List.append_inj' whole (by simp only [At.frames,List.length_cons,List.length_append,
    blocks_length,At.previous_length])).2
  obtain ⟨binding,blocks⟩ := List.cons.inj suffix
  have msg := congrArg Frame.message binding
  change NativeGoldAccumulatorWire.payload _ _ _ _ = NativeGoldAccumulatorWire.payload _ _ _ _ at msg
  unfold NativeGoldAccumulatorWire.payload at msg
  obtain ⟨shape,rest⟩ := NativeGoldAccumulatorWire.shapeCodec.prefix_injective _ _ _ _ msg
  obtain ⟨initial,rest⟩ := NativeLookupRequestWire.rowCodec.prefix_injective _ _ _ _ rest
  obtain ⟨last,keys⟩ := NativeLookupRequestWire.rowCodec.prefix_injective _ _ _ _ rest
  have earlier := (List.append_inj blocks (by rw [blocks_length,blocks_length,a.previous_length,b.previous_length])).1
  have receipts := congrArg (List.filter (fun f : Frame => f.kind = 5)) earlier
  rw [blocks_receipts,blocks_receipts] at receipts
  exact ⟨shape,initial,last,(NativePrefixCodec.vector (NativePrefixCodec.product NativeByteCodec.digest
    NativeByteCodec.digest)).encode_injective keys,receipts⟩

theorem At.earlier_draw (a : At M i) (e : Draw × Pair) (inside : e ∈ a.previous) :
    NativeGoldNttRelationSampling.Checked a.ctx.fieldFuel a.world e ∧
    NativeGoldNttCompressionLayout.Drawn a.world e.1
      (run (program a.ctx a.choose a.memory) a.world).run.2 ∧
    ReceiptFrameView.frame a.world e.1.state.phase ∈ ReceiptFrameView.frames a.entry.1.state.phase.pending.input := by
  obtain ⟨j,found⟩ := List.getElem?_of_mem (List.mem_of_mem_take inside)
  have facts := NativeGoldAccumulatorChallengeLayout.verified_pair a.ctx a.choose a.memory a.world
    a.work a.result a.verified a.width j e found
  have origin := program_origin a.ctx a.choose a.memory a.world a.work a.result a.verified
  have trace := NativeGoldAccumulatorSampling.compress_trace a.work.queries.bound.first.parameters.width a.ctx.fieldFuel
    a.work.queries.bound.first.parameters.numVariables.val ⟨a.work.queries.bound.parent,[]⟩ a.world
  obtain ⟨_,checked⟩ := trace.completed a.work.queries.compression origin.sampled
  refine ⟨(checked e (List.mem_of_mem_take inside)).resolve_left (by simp), facts.2.1,?_⟩
  obtain ⟨frames,bytes,valid⟩ := a.framed
  rw [a.layout.1,bytes]
  apply NativeGoldNttCompressionLayout.quoted frames _ valid a.layout.2
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨e,inside,List.mem_append_right _ (by simp)⟩))

/-- Earlier native compression matrices agree on the receipt-completed
first-read fibre outside the charged receipt coverage and collision events. -/
theorem prefix_pairs_fixed {A : Type} (ambient : OracleProgram.Program A) (a : At M i) (b : At N i)
    (history : (run (program a.ctx a.choose a.memory) a.world).run.2.Sublist (run ambient a.world).run.2)
    (otherHistory : (run (program b.ctx b.choose b.memory) b.world).run.2.Sublist (run ambient b.world).run.2)
    (same : a.entry.1.state.phase.pending.input = b.entry.1.state.phase.pending.input)
    (first : ProgramFirstStreamRead.First ambient a.world a.entry.1.state.phase.pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun w => OracleProgram.runPrefix first.position ambient w) b.world).run =
      (ReceiptCandidateCompletion.extend (fun w => OracleProgram.runPrefix first.position ambient w) a.world).run)
    (safe : ¬ProgramReceiptCoverage.Bad ambient a.world) (otherSafe : ¬ProgramReceiptCoverage.Bad ambient b.world)
    (collisionSafe : ¬ProgramReceiptCollision.Bad ambient a.world) :
    a.previous.map Prod.snd = b.previous.map Prod.snd := by
  have frames := (same_key a b same).2.2.2.2
  apply List.ext_getElem
  · simp only [List.length_map,At.previous_length]
  · intro j left right
    simp only [List.length_map] at left right
    have eqFrame := congrArg (fun xs : List Frame => xs[j]?) frames
    simp only [List.getElem?_map,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,
      Option.map_some,Option.some.injEq] at eqFrame
    obtain ⟨checked,drawn,quoted⟩ := a.earlier_draw _ (List.getElem_mem left)
    obtain ⟨otherChecked,otherDrawn,otherQuoted⟩ := b.earlier_draw _ (List.getElem_mem right)
    have values := NativeGoldNttCompressionFixation.draw_fixed ambient a.world b.world _ first fiber safe otherSafe
      collisionSafe _ _ (drawn.mono history) (otherDrawn.mono otherHistory) quoted (same ▸ otherQuoted) eqFrame
    have words := congrArg (List.map NativePrimeRequest.goldWord) values
    change b.previous[j].1.values = a.previous[j].1.values at words
    have paired := otherChecked.2
    rw [words,checked.2] at paired
    simpa only [List.getElem_map] using Option.some.inj paired

open NativeFields (Goldilocks goldilocksModulus)
open CompletedFirstReadKernel (completed)
open InputIndexedOracle (law)
open MeasureTheory ProbabilityTheory

theorem At.collected (a : At M i) (event : (Fin 4 → Goldilocks) → Prop)
    (hit : event (fun lane => (a.entry.1.state.values[lane.val]?.getD 0 : Goldilocks))) :
    NativeGoldVectorEventLaw.Collected 4 event a.entry.1.state.phase.pending.input a.world := by
  have origin := program_origin a.ctx a.choose a.memory a.world a.work a.result a.verified
  have trace := NativeGoldAccumulatorSampling.compress_trace a.work.queries.bound.first.parameters.width a.ctx.fieldFuel
    a.work.queries.bound.first.parameters.numVariables.val ⟨a.work.queries.bound.parent,[]⟩ a.world
  have info := trace.requests a.work.queries.compression origin.sampled a.entry (List.mem_of_getElem? a.found)
  have count := congrArg Fin.val (info.resolve_left (by simp)).2
  have drawn := (NativeGoldAccumulatorChallengeLayout.verified_pair a.ctx a.choose a.memory a.world
    a.work a.result a.verified a.width i a.entry a.found).2.1
  obtain ⟨budget,values⟩ := NativeGoldNttCompressionLayout.values drawn
  have atCount (n : ℕ) (eq : a.entry.1.request.count.val = n) :
      NativeFieldVectorLaw.values goldilocksModulus budget n
        (NativeGoldNttCompressionLayout.phase a.entry.1.request) a.world =
        some (fun lane : Fin n => (a.entry.1.state.values[lane.val]?.getD 0 : Goldilocks)) := by
    cases eq
    exact values
  rw [drawn.pending]
  apply NativeGoldVectorEventLaw.collected_of_phase _ _ _ _ rfl
  exact ⟨budget,by rw [atCount 4 (count.trans a.width)]; exact hit⟩

/-- Data available to the round polynomial before the selected read. -/
abbrev Reader := NativeGoldAccumulatorWire.Shape → NativeLookupRequestWire.Row → NativeLookupRequestWire.Row →
  NativePrefixCodec.Vector NativeCanonicalLookupWire.Source → List Pair → List NativeTranscript.Observation → Polynomial Goldilocks

def At.difference (a : At M i) (read : Reader) (past : List NativeTranscript.Observation) :=
  read a.ctx.shape a.ctx.initial a.ctx.final a.work.queries.bound.keys (a.previous.map Prod.snd) past

/-- Conditional rate for any degree-seven round polynomial reconstructed
from the binding, the earlier matrices and the actual first-read history. -/
theorem conditional_roots {A : Type} (ambient : OracleProgram.Program A) (a : At M i) (read : Reader)
    (history : (run (program a.ctx a.choose a.memory) a.world).run.2.Sublist (run ambient a.world).run.2)
    (first : ProgramFirstStreamRead.First ambient a.world a.entry.1.state.phase.pending.input)
    (safe : ¬ProgramReceiptCoverage.Bad ambient a.world) (collisionSafe : ¬ProgramReceiptCollision.Bad ambient a.world)
    (nonzero : a.difference read (OracleProgram.runPrefix first.position ambient a.world).run.2 ≠ 0)
    (degree : (a.difference read (OracleProgram.runPrefix first.position ambient a.world).run.2).natDegree ≤ 7) :
    (law[|{w | (completed ambient first.position w).run = (completed ambient first.position a.world).run}])
      {w | ∃ b : At N i, b.world = w ∧
        (run (program b.ctx b.choose b.memory) b.world).run.2.Sublist (run ambient b.world).run.2 ∧
        a.entry.1.state.phase.pending.input = b.entry.1.state.phase.pending.input ∧
        ¬ProgramReceiptCoverage.Bad ambient b.world ∧
        ∀ lane : Fin 4, (b.difference read (OracleProgram.runPrefix first.position ambient w).run.2).eval
          (b.entry.1.state.values[lane.val]?.getD 0 : Goldilocks) = 0} ≤
      ((7 : ENNReal) / Fintype.card Goldilocks)^4 := by
  obtain ⟨frames,bytes,_⟩ := a.framed
  have encoded := a.layout.1
  rw [bytes,← encodeMany_append] at encoded
  apply le_trans (NativeGoldVectorEventLaw.conditional ambient a.world _ first _ encoded 4
    (fun values => ∀ lane, (a.difference read (OracleProgram.runPrefix first.position ambient a.world).run.2).eval
      (values lane) = 0) _ ?_) (NativeGoldVectorEventLaw.roots_bound 4 7 _ nonzero degree)
  rintro w fiber ⟨b,rfl,otherHistory,same,otherSafe,roots⟩
  obtain ⟨shape,initial,last,keys,_⟩ := same_key a b same
  have pairs := prefix_pairs_fixed ambient a b history otherHistory same first fiber safe otherSafe collisionSafe
  have past := ReceiptCandidateCompletion.old_packet (fun w => OracleProgram.runPrefix first.position ambient w) _ _ fiber
  have collected := b.collected (fun values => ∀ lane : Fin 4,
    (b.difference read (OracleProgram.runPrefix first.position ambient b.world).run.2).eval (values lane) = 0) roots
  simpa only [At.difference,← shape,← initial,← last,← keys,← pairs,congrArg Prod.snd past,← same] using collected

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChallengeBinding
