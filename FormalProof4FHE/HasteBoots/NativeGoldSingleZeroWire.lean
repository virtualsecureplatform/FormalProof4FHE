module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight
@[expose] public section

/-! The single native packed ZeroCheck path used by canonical PBS v12.
It binds a shape, not a batch vector, and has no equality-index frame.
Tail proof guards and reduced-shape/claim binding occur after the first
challenge and reduction, including when there are no tail rounds. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance First Row)
open NativeGoldPackedZeroPreflight (Info)
open NativeTranscript (Transcript)
open NativeFieldRepresentation (GoldWord)

def bindShape (parent : Transcript) (shape : Shape) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed zerocheck v1") (NativeGoldPackedShape.shapeCodec.encode shape)

def bindFirst (parent : Transcript) (first : First) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed zero first message") (NativeGoldPackedZeroWire.firstCodec.encode first)

def bindRound (parent : Transcript) (message : Row) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed round") (NativeLookupRequestWire.rowCodec.encode message)

inductive Error where
  | metadata | first
  deriving DecidableEq

def begin (parent : Transcript) (shape : Shape) (proof : Instance) : Except Error (Transcript × Info) :=
  match NativeGoldPackedZeroPreflight.metadata shape with
  | none => .error .metadata
  | some info => if NativeGoldPackedChecks.checkFirst shape proof.first then .ok (bindShape parent shape,info) else .error .first

def beginTail (parent : Transcript) (shape : Shape) (proof : Instance) (expected : List GoldWord) : Option Transcript :=
  (NativeGoldPackedZeroPreflight.reducedShape shape).bind (fun reduced =>
    (NativeGoldPackedShape.validate reduced).bind (fun degree =>
      if proof.rest.val.length ≠ reduced.numVariables.val ∨ proof.rest.val.any (fun row => decide (row.val.length ≠ degree+1)) then none else
        if expected.length ≠ reduced.width.val then none else
          if fits : expected.length < 2^64 then
            let bound := NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed sumcheck v1") (NativeGoldPackedShape.shapeCodec.encode reduced)
            some (NativeTranscript.appendBytes bound (NativeTranscript.utf8 "packed claimed sum")
              (NativeLookupRequestWire.rowCodec.encode ⟨expected,fits⟩))
          else none))

theorem begin_spec (parent bound : Transcript) (shape : Shape) (proof : Instance) (info : Info)
    (computed : begin parent shape proof = .ok (bound,info)) :
    NativeGoldPackedZeroPreflight.metadata shape = some info ∧ NativeGoldPackedChecks.checkFirst shape proof.first = true ∧
      bound = bindShape parent shape := by
  unfold begin at computed
  cases metadata : NativeGoldPackedZeroPreflight.metadata shape with
  | none => simp only [metadata] at computed; cases computed
  | some found =>
      simp only [metadata] at computed
      split at computed
      · rename_i checked
        obtain ⟨same,infoAt⟩ := Prod.mk.inj (Except.ok.inj computed)
        subst info
        exact ⟨rfl,checked,same.symm⟩
      · contradiction

theorem beginTail_spec (parent bound : Transcript) (shape : Shape) (proof : Instance) (expected : List GoldWord)
    (computed : beginTail parent shape proof expected = some bound) :
    ∃ reduced degree, ∃ fits : expected.length < 2^64,
      NativeGoldPackedZeroPreflight.reducedShape shape = some reduced ∧ NativeGoldPackedShape.validate reduced = some degree ∧
      proof.rest.val.length = reduced.numVariables.val ∧ (∀ row ∈ proof.rest.val, row.val.length = degree+1) ∧
      expected.length = reduced.width.val ∧
      bound = NativeTranscript.appendBytes
        (NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed sumcheck v1") (NativeGoldPackedShape.shapeCodec.encode reduced))
        (NativeTranscript.utf8 "packed claimed sum") (NativeLookupRequestWire.rowCodec.encode ⟨expected,fits⟩) := by
  obtain ⟨reduced,reducedAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨degree,degreeAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · contradiction
  · rename_i proofShape
    split at rest
    · contradiction
    · rename_i expectedShape
      split at rest
      · rename_i fits
        have same := Option.some.inj rest
        refine ⟨reduced,degree,fits,reducedAt,degreeAt,?_,?_,?_,same.symm⟩
        · exact Classical.not_not.mp (not_or.mp proofShape).1
        · have rows := (not_or.mp proofShape).2
          simpa only [List.any_eq_true,not_exists,not_and,ne_eq,decide_eq_true_eq,not_not] using rows
        · exact Classical.not_not.mp expectedShape
      · contradiction

theorem bindShape_input (parent : Transcript) (shape : Shape) :
    (bindShape parent shape).input = parent.input ++ TranscriptFrame.encode
      ⟨1,NativeTranscript.utf8 "packed zerocheck v1",NativeGoldPackedShape.shapeCodec.encode shape⟩ := rfl

end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire
