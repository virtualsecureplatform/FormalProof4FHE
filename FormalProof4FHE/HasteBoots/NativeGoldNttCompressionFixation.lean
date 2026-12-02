module
public import FormalProof4FHE.HasteBoots.NativeGoldNttCompressionLayout
public import FormalProof4FHE.HasteBoots.ReceiptDigestFixation
public import FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
public import FormalProof4FHE.HasteBoots.ProgramFirstReadFiber
public import FormalProof4FHE.HasteBoots.ProgramReceiptCollision
@[expose] public section

/-! What is fixed at the first positive read of a compression stream of a
prepared native NTT sampling run. Two prepared runs inside the same program,
in two worlds of one receipt-completed fibre of that first read, whose
compression requests of the same index have the same stream input, have the
same shape, context digests, source roots, received folded polynomials,
row-point values and earlier compression pairs, outside the receipt coverage
events of both worlds and the receipt collision event of the reference world.

Claimed: this deterministic statement (`fixation`) and its single-draw core
(`draw_fixed`). Not claimed: any probability bound; nothing about the table
root word, the parent transcript or the later compression pairs. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttCompressionFixation
open NativeGoldNttCompressionLayout (phase Drawn Layout layout suffix)
open NativeGoldNttRelationWire (Shape Proof)
open NativeGoldNttRelationSampling (Draw Prepared Compression)
open NativeGoldBlockCode (Tables Stored)
open NativeSharedLookupParent (Oracle)
open NativeGoldCoefficientsQuery (Pair)
open NativeTranscript (Transcript)
open NativeTranscriptFraming (Framed)
open TranscriptFrame (Frame encodeMany)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

/-- A draw whose receipt is quoted by the first-read input has the same
recorded values as a draw of another world of the fibre with the same receipt
frame. -/
theorem draw_fixed {A : Type} (program : Program A) (world other : World) (input : Input)
    (first : ProgramFirstStreamRead.First program world input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (safe : ¬ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ProgramReceiptCoverage.Bad program other)
    (collisionSafe : ¬ProgramReceiptCollision.Bad program world) (draw otherDraw : Draw)
    (drawn : Drawn world draw (run program world).run.2) (otherDrawn : Drawn other otherDraw (run program other).run.2)
    (quoted : ReceiptFrameView.frame world draw.state.phase ∈ ReceiptFrameView.frames input)
    (otherQuoted : ReceiptFrameView.frame other otherDraw.state.phase ∈ ReceiptFrameView.frames input)
    (sameFrame : ReceiptFrameView.frame world draw.state.phase = ReceiptFrameView.frame other otherDraw.state.phase) :
    otherDraw.state.values = draw.state.values := by
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix first.position program candidate) world other fiber
  have named := QuotedReceiptFirstRead.named program world input draw.state.phase first quoted drawn.receipt safe
  have otherNamed := QuotedReceiptFirstRead.named program other input otherDraw.state.phase
    (ProgramFirstReadFiber.transport first other old) otherQuoted otherDrawn.receipt otherSafe
  simp only [ProgramFirstReadFiber.position] at otherNamed
  have messages : (NativeTranscript.receipt world draw.state.phase.consumed).run.1 =
      (NativeTranscript.receipt other otherDraw.state.phase.consumed).run.1 := congrArg Frame.message sameFrame
  rcases ReceiptDigestFixation.coefficients_on_fiber (OracleProgram.prefix_replay first.position program) world other
      goldilocksModulus (by decide +kernel) draw.state otherDraw.state drawn.traced otherDrawn.traced named otherNamed fiber
      (ReceiptDigestFixation.receipt_digest_equal _ _ _ _ messages) with equal | bad
  · exact equal
  · exact False.elim (collisionSafe (ProgramReceiptCollision.prefix_covers program world first.position bad))

/-- Everything a compression request input binds is fixed on the
receipt-completed fibre of its first read. -/
theorem fixation {A : Type} (program : Program A)
    (tables otherTables : Tables) (parent otherParent : Transcript) (shape otherShape : Shape)
    (co ev otherCo otherEv : Oracle Stored) (proof otherProof : Proof) (fuel otherFuel : ℕ) (world other : World)
    (work otherWork : Prepared)
    (computed : (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.1 = .prepared work)
    (otherComputed : (run (NativeGoldNttRelationSampling.program otherTables otherParent otherShape otherCo otherEv otherProof
      otherFuel) other).run.1 = .prepared otherWork)
    (history : (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.2.Sublist
      (run program world).run.2)
    (otherHistory : (run (NativeGoldNttRelationSampling.program otherTables otherParent otherShape otherCo otherEv otherProof
      otherFuel) other).run.2.Sublist (run program other).run.2)
    (framed : Framed parent) (otherFramed : Framed otherParent)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (otherWidth : otherShape.width.val ≤ 4) (otherPolynomial : otherShape.polynomialSize.val ≤ 1024)
    (index : ℕ) (entry otherEntry : Draw × Pair)
    (found : work.compression.entries[index]? = some entry)
    (otherFound : otherWork.compression.entries[index]? = some otherEntry)
    (first : ProgramFirstStreamRead.First program world (phase entry.1.request).pending.input)
    (same : (phase entry.1.request).pending.input = (phase otherEntry.1.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run)
    (safe : ¬ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ProgramReceiptCoverage.Bad program other)
    (collisionSafe : ¬ProgramReceiptCollision.Bad program world) :
    otherShape = shape ∧ otherWork.bound.contexts = work.bound.contexts ∧ otherCo.root = co.root ∧ otherEv.root = ev.root ∧
      otherProof.coefficients = proof.coefficients ∧ otherProof.evaluations = proof.evaluations ∧
      otherWork.rows.state.values = work.rows.state.values ∧
      otherWork.compression.pairs.take index = work.compression.pairs.take index := by
  have arranged := layout tables parent shape co ev proof fuel world work computed
  have otherArranged := layout otherTables otherParent otherShape otherCo otherEv otherProof otherFuel other otherWork otherComputed
  obtain ⟨frames,bytes,valid⟩ := framed
  obtain ⟨otherFrames,otherBytes,otherValid⟩ := otherFramed
  have added := NativeGoldNttCompressionLayout.suffix_valid tables parent shape co ev proof fuel world work computed
    width polynomial index
  have otherAdded := NativeGoldNttCompressionLayout.suffix_valid otherTables otherParent otherShape otherCo otherEv otherProof
    otherFuel other otherWork otherComputed otherWidth otherPolynomial index
  have input := (arranged.entries index entry found).2.2.2.2
  have otherInput := (otherArranged.entries index otherEntry otherFound).2.2.2.2
  rw [bytes] at input
  rw [otherBytes] at otherInput
  have whole : encodeMany (frames ++ suffix world shape co ev proof work index) =
      encodeMany (otherFrames ++ suffix other otherShape otherCo otherEv otherProof otherWork index) := by
    rw [NativeGoldNttCompressionLayout.encodeMany_append,NativeGoldNttCompressionLayout.encodeMany_append,← input,← otherInput]
    exact same
  have lists := TranscriptFrame.encodeMany_injective _ _
    (fun frame member => (List.mem_append.mp member).elim (valid frame) (added frame))
    (fun frame member => (List.mem_append.mp member).elim (otherValid frame) (otherAdded frame)) whole
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  have otherInside := (List.getElem?_eq_some_iff.mp otherFound).choose
  have count : (work.compression.entries.take index).length = (otherWork.compression.entries.take index).length := by
    rw [List.length_take,List.length_take,Nat.min_eq_left inside.le,Nat.min_eq_left otherInside.le]
  have suffixes := (List.append_inj' lists (by
    rw [NativeGoldNttCompressionLayout.suffix_length,NativeGoldNttCompressionLayout.suffix_length,count])).2
  obtain ⟨shapeEq,contextsEq,coEq,evEq,coefficientsEq,evaluationsEq,rowsFrame,receipts⟩ :=
    NativeGoldNttCompressionLayout.suffix_eq suffixes count
  have fixed (draw otherDraw : Draw) (drawn : Drawn world draw (run program world).run.2)
      (otherDrawn : Drawn other otherDraw (run program other).run.2)
      (member : ReceiptFrameView.frame world draw.state.phase ∈ suffix world shape co ev proof work index)
      (otherMember : ReceiptFrameView.frame other otherDraw.state.phase ∈
        suffix other otherShape otherCo otherEv otherProof otherWork index)
      (sameFrame : ReceiptFrameView.frame world draw.state.phase = ReceiptFrameView.frame other otherDraw.state.phase) :
      otherDraw.state.values = draw.state.values := by
    apply draw_fixed program world other _ first fiber safe otherSafe collisionSafe draw otherDraw drawn otherDrawn ?_ ?_ sameFrame
    · rw [input]
      exact NativeGoldNttCompressionLayout.quoted frames _ valid added world _ member
    · rw [same,otherInput]
      exact NativeGoldNttCompressionLayout.quoted otherFrames _ otherValid otherAdded other _ otherMember
  have rowsEq := fixed work.rows otherWork.rows (arranged.rows.mono history) (otherArranged.rows.mono otherHistory)
    (NativeGoldNttCompressionLayout.rows_member world shape co ev proof work index)
    (NativeGoldNttCompressionLayout.rows_member other otherShape otherCo otherEv otherProof otherWork index) rowsFrame
  refine ⟨shapeEq.symm,contextsEq.symm,coEq.symm,evEq.symm,coefficientsEq.symm,evaluationsEq.symm,rowsEq,?_⟩
  apply List.ext_getElem?
  intro earlier
  simp only [List.getElem?_take,Compression.pairs,List.getElem?_map]
  split
  · rename_i less
    have leftInside : earlier < work.compression.entries.length := by omega
    have rightInside : earlier < otherWork.compression.entries.length := by omega
    have leftAt := List.getElem?_eq_getElem leftInside
    have rightAt := List.getElem?_eq_getElem rightInside
    have leftFacts := arranged.entries earlier _ leftAt
    have rightFacts := otherArranged.entries earlier _ rightAt
    have frameEq := congrArg (fun entries : List Frame => entries[earlier]?) receipts
    simp only [List.getElem?_map,List.getElem?_take,less,ite_true,leftAt,rightAt,Option.map_some] at frameEq
    have valuesEq := fixed _ _ (leftFacts.2.2.2.1.mono history) (rightFacts.2.2.2.1.mono otherHistory)
      (NativeGoldNttCompressionLayout.entry_member world shape co ev proof work index earlier less _ leftAt)
      (NativeGoldNttCompressionLayout.entry_member other otherShape otherCo otherEv otherProof otherWork index earlier less _ rightAt)
      (Option.some.inj frameEq)
    have words : otherWork.compression.entries[earlier].1.values = work.compression.entries[earlier].1.values :=
      congrArg (List.map NativePrimeRequest.goldWord) valuesEq
    have paired := rightFacts.2.2.1.2
    rw [words,leftFacts.2.2.1.2] at paired
    rw [leftAt,rightAt,Option.map_some,Option.map_some,Option.some.inj paired]
  · rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldNttCompressionFixation
