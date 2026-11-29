module
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
public import FormalProof4FHE.HasteBoots.NativeIndexFirstReadLaw
public import FormalProof4FHE.HasteBoots.SingleOpeningExposure
@[expose] public section

/-! A completed native column request appends the entire sampled byte
block to its request key. Descendants therefore fix its ordered draw
through their literal bytes, including descendants queried early. -/
namespace FormalProof4FHE.HasteBoots.NativeIndexQuoteView
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript)
open TranscriptFrame (Frame encodeMany)
open OracleProgram (run)
open NativeTranscriptExtension (Extends)
open NativeUsizeMessage (Usize)
noncomputable section

/-- Recover the first frame following the known earlier request key in
the later transcript. -/
def response (requestInput laterInput : Input) : Option Frame := do
  let earlier ← TranscriptFrame.decodeAll requestInput
  let later ← TranscriptFrame.decodeAll laterInput
  if later.take earlier.length = earlier then (later.drop earlier.length).head? else none

theorem response_at (earlier later : List Frame) (frame : Frame)
    (before : TranscriptFrame.decodeAll (encodeMany earlier) = some earlier)
    (after : TranscriptFrame.decodeAll (encodeMany (earlier ++ frame :: later)) = some (earlier ++ frame :: later)) :
    response (encodeMany earlier) (encodeMany (earlier ++ frame :: later)) = some frame := by
  simp only [response, before, after, Option.bind_eq_bind, Option.bind_some, List.take_left, ite_true, List.drop_left, List.head?_cons]

/-- The exact raw byte block of the original completed request is committed
as the next frame after its request key in every framed descendant. -/
theorem raw_quote (parent target : Transcript) (label : Input) (domain count : Usize)
    (world : World) (result : NativeIndexRequest.Result)
    (executed : (run (NativeIndexRequest.request parent label domain count) world).run.1 = some result)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (framed : NativeTranscriptFraming.Framed parent)
    (descendant : Extends result.transcript target) :
    let key := NativePrequeryIndexLaw.requestInput parent label domain count
    response key target.input = some ⟨3, label, InputIndexedOracle.bytes world key 0 (count.val * 8)⟩ := by
  dsimp only
  have valid := NativeIndexRequest.accepted_check parent label domain count world result executed
  have countFits : count.val * 8 < TranscriptFrame.lengthLimit := (NativeIndexRequest.check_iff _ _).mp valid |>.2
  have req : TranscriptFrame.Valid ⟨2, label, TranscriptFrame.littleEndian 8 (count.val * 8)⟩ :=
    ⟨labelFits, by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩
  have prepared := NativeTranscriptFraming.of_extension framed (NativePrimeIndexExtension.index_prepare parent domain)
  have pending := NativeTranscriptFraming.of_extension prepared
    (NativeTranscriptExtension.absorb (NativeIndexRequest.prepare parent domain) 2 label
      (TranscriptFrame.littleEndian 8 (count.val * 8)) req)
  obtain ⟨earlier, exactKey, earlierValid⟩ := pending
  change NativePrequeryIndexLaw.requestInput parent label domain count = encodeMany earlier at exactKey
  let key := NativePrequeryIndexLaw.requestInput parent label domain count
  let bytes := InputIndexedOracle.bytes world key 0 (count.val * 8)
  let quoted : Frame := ⟨3, label, bytes⟩
  have quoteValid : TranscriptFrame.Valid quoted := ⟨labelFits, by
    change bytes.length < TranscriptFrame.lengthLimit
    rw [InputIndexedOracle.bytes_length]
    exact countFits⟩
  rw [NativeIndexRequest.run_request parent label domain count world valid] at executed
  have resultInput : result.transcript.input = key ++ TranscriptFrame.encode quoted := by
    rw [←Option.some.inj executed]
    rfl
  obtain ⟨tail, tailValid, targetInput, _⟩ := descendant
  have exactTarget : target.input = encodeMany (earlier ++ quoted :: tail) := by
    rw [targetInput, resultInput, show key = encodeMany earlier from exactKey, SingleOpeningExposure.encodeMany_append]
    simp only [encodeMany, List.append_assoc]
  change response key target.input = some quoted
  rw [show key = encodeMany earlier from exactKey, exactTarget]
  apply response_at
  · exact TranscriptFrame.decodeAll_encodeMany earlier earlierValid
  · apply TranscriptFrame.decodeAll_encodeMany
    intro frame member
    rcases List.mem_append.mp member with old | added
    · exact earlierValid frame old
    · rcases List.mem_cons.mp added with rfl | rest
      · exact quoteValid
      · exact tailValid frame rest

/-- A matching earlier request key and matching descendant input fix the
original ordered draw across both executions. -/
theorem ordered_eq {left right later laterOther : Transcript}
    (label : Input) (domain count : Usize) (world other : World) (first second : NativeIndexRequest.Result)
    (executed : (run (NativeIndexRequest.request left label domain count) world).run.1 = some first)
    (otherExecuted : (run (NativeIndexRequest.request right label domain count) other).run.1 = some second)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (leftFramed : NativeTranscriptFraming.Framed left) (rightFramed : NativeTranscriptFraming.Framed right)
    (leftDescendant : Extends first.transcript later) (rightDescendant : Extends second.transcript laterOther)
    (sameKey : NativePrequeryIndexLaw.requestInput left label domain count =
      NativePrequeryIndexLaw.requestInput right label domain count) (sameLater : later.input = laterOther.input) :
    first.draws = second.draws := by
  have leftQuote := raw_quote left later label domain count world first executed labelFits leftFramed leftDescendant
  have rightQuote := raw_quote right laterOther label domain count other second otherExecuted labelFits rightFramed rightDescendant
  dsimp only at leftQuote rightQuote
  rw [sameKey, sameLater] at leftQuote
  have bytes := congrArg Frame.message (Option.some.inj (leftQuote.symm.trans rightQuote))
  have leftValid := NativeIndexRequest.accepted_check _ _ _ _ _ _ executed
  have rightValid := NativeIndexRequest.accepted_check _ _ _ _ _ _ otherExecuted
  rw [NativeIndexRequest.run_request left label domain count world leftValid] at executed
  rw [NativeIndexRequest.run_request right label domain count other rightValid] at otherExecuted
  rw [←Option.some.inj executed, ←Option.some.inj otherExecuted]
  -- The typed ordered decoder uses exactly the literal raw byte block.
  exact congrArg (NativeIndexRequest.ordered domain.val count.val) ((congrArg (fun key =>
    InputIndexedOracle.bytes world key 0 (count.val * 8)) sameKey).trans bytes)

/-- Project the native ordered vector out of the literal response frame. -/
def draw (bits count : ℕ) (earlier target : Input) : Option (Fin count → Fin (2^bits)) := do
  let frame ← response earlier target
  if frame.kind = 3 then NativeGoldPcsDraws.typed bits count (NativeIndexRequest.ordered (2^bits) count frame.message)
  else none

theorem draw_quote (parent target : Transcript) (label : Input) (domain count : Usize)
    (world : World) (result : NativeIndexRequest.Result) (bits : ℕ)
    (executed : (run (NativeIndexRequest.request parent label domain count) world).run.1 = some result)
    (power : domain.val = 2^bits) (labelFits : label.length < TranscriptFrame.lengthLimit)
    (framed : NativeTranscriptFraming.Framed parent) (descendant : Extends result.transcript target) :
    draw bits count.val (NativePrequeryIndexLaw.requestInput parent label domain count) target.input =
      NativeGoldPcsDraws.typed bits count.val result.draws := by
  have quoted := raw_quote parent target label domain count world result executed labelFits framed descendant
  dsimp only at quoted
  have valid := NativeIndexRequest.accepted_check _ _ _ _ _ _ executed
  rw [NativeIndexRequest.run_request _ _ _ _ _ valid] at executed
  rw [←Option.some.inj executed]
  simp only [draw, quoted, Option.bind_eq_bind, Option.bind_some, ite_true, power]
  rfl


/-- A quoted block follows its request frame, so the descendant is a
distinct oracle input. -/
theorem keys_ne_of_draw {bits count : ℕ} {earlier target : Input}
    {sample : Fin count → Fin (2^bits)} (found : draw bits count earlier target = some sample) :
    earlier ≠ target := by
  intro same
  subst target
  have empty : response earlier earlier = none := by
    cases parsed : TranscriptFrame.decodeAll earlier with
    | none => simp only [response, parsed, Option.bind_eq_bind, Option.bind_none]
    | some frames =>
      simp only [response, parsed, Option.bind_eq_bind, Option.bind_some, List.take_length, ite_true,
        List.drop_length, List.head?_nil]
  simp only [draw, empty, Option.bind_eq_bind, Option.bind_none] at found
  contradiction


end
end FormalProof4FHE.HasteBoots.NativeIndexQuoteView
