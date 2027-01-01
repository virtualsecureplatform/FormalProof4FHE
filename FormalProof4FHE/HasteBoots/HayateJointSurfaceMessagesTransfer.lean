module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesSamples

@[expose] public section
/-! Account for the initial transcript and the projected opening between the two ordinary histories. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open InputIndexedOracle (World)
open Wire (Bytes)
open HayateRustTokens (Token Event)
open HayateFlow (Cursor)
open HayatePayload (Stream fields atSlot parent child)
open HayateRustFrames (CleanLabel values values_append values_field values_skip kept_bytes field_valid)
open HayateHistory (Page frames)
open NativeTranscript (Transcript utf8 absorb appendBytes challengeBytes requestInput forkChild)
open HayateParent (decoded)
open CircuitFlow (Visit Park snapshot unpark Seen)
open TranscriptFrame (Frame lengthLimit littleEndian)
open HayateCallList (effective)
open HayateConsistency (Log)
namespace Caller.Messages
variable {α : Type} {w : World} {x y u z : Cursor} {t : Token} {ts us : List Token}
    {xs ys : List Bytes} {log : CallLog α} {first second : ArgumentsAt α}
variable {a b key : Bytes} {s owner : Transcript} {j n : ℕ}
    {park : Park} {page : Page} {X : Type} {enc : X ↪ Bytes}
    {db : Log X} {here : List Bytes} {root extra : Stream}


open NativeRootMessage (Digest)
open InputIndexedOracle (block)
open NativeBatch (Path Fits parentLabel label contextLabel)
open HayateDeferredBytes (statement)
variable {r : ℕ} {p : HayateReadRows.Plan r} {u' : NativeBatch.Input p} {pf : Vectors.Proof}
    {app : Bytes} {profile : Digest}

theorem fresh (app : Bytes) (profile : Digest) (fit : app.length < lengthLimit) :
    ∀ name, values name (NativeTranscript.new app profile) = [] := by
  have tag : TranscriptFrame.decodeAll (NativeTranscript.new app profile).input =
      some (HayateParent.header app profile) := by
    apply (TranscriptFrame.decodeAll_eq_some_iff ..).mpr
    constructor
    · intro t ht
      simp only [HayateParent.header,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      · unfold TranscriptFrame.Valid;decide +kernel
      · exact ⟨by change (utf8 "application").length < _;decide +kernel,fit⟩
      exact ⟨by change (utf8 "trusted profile").length < _;decide +kernel,
        by rw [List.length_ofFn];decide⟩
    simp only [NativeTranscript.new,absorb,HayateParent.header,TranscriptFrame.encodeMany,
      List.nil_append,List.append_assoc,List.append_nil]
  intro name
  rw [values,frames,tag]
  rfl

theorem Mirrors.start (init : Began x app profile) : Mirrors x (.top []) := by
  rw [init.start]
  exact .top rfl (fresh app profile init.fit)

/-- The first opening contributes the claim record to the parent. The
messages and draws made by its own child stay inside that child. -/
def transfer (xs : Stream) (job : NativeBatch.Input p) :=
  xs ++ [HayatePayload.message parentLabel ((statement p job.ctx).encode job.claim)]

theorem transfer_fields (path : Path w u' pf s) (ok : Fits u' pf)
    (dec : decoded s.input) (result : Digest)
    (prior : ∀ name, values name s = fields name root) :
    ∀ name, values name (path.closed result).1 = fields name (transfer root u') := by
  have written := NativeBatch.announced (u := u') (parent := s) ⟨dec,rfl⟩ ok
  have mark : TranscriptFrame.Valid ⟨6,utf8 label,utf8 contextLabel⟩ :=
    ⟨by decide +kernel,by decide +kernel⟩
  have ask : TranscriptFrame.Valid ⟨2,utf8 "classical child seed",littleEndian 8 64⟩ :=
    ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
  let val := block w (Path.forkKey u' s).input 0 64
  have reply : TranscriptFrame.Valid ⟨3,utf8 "classical child seed",List.ofFn val⟩ :=
    ⟨by change (utf8 "classical child seed").length < _;decide +kernel,
      by rw [List.length_ofFn];decide⟩
  have close : TranscriptFrame.Valid ⟨7,utf8 label,List.ofFn (block w (path.finishKey result) 0 64)⟩ :=
    ⟨by change (utf8 label).length < _;decide +kernel,by rw [List.length_ofFn];decide⟩
  have marked := (HayateParent.next written.1 mark).1
  have asked := (HayateParent.next marked ask).1
  have opened := (HayateParent.next asked reply).1
  intro name
  have step : values name (NativeBatch.parentStep u' s) = fields name (transfer root u') := by
    rw [transfer,HayatePayload.message,fields_snoc,←prior]
    exact values_append (a := utf8 parentLabel) dec (by decide +kernel) ok.claims name
  exact (values_skip opened close (by decide) _).trans
    ((values_skip asked reply (by decide) _).trans
      ((values_skip marked ask (by decide) _).trans
        ((values_skip written.1 mark (by decide) _).trans step)))

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
