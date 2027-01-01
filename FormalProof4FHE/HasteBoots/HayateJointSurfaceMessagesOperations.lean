module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesBuffer

@[expose] public section
/-! The message replay agrees with the transcript through forks, queries and returns. -/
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
variable {state : Buffer}


theorem Mirrors.fork (h : Mirrors x state) (dec : decoded x.current.input)
    (free : x.parent = none) (fit : a.length < lengthLimit) (len : b.length < lengthLimit)
    (w : World) :
    Mirrors (HayateFlow.split x a (forkChild w x.current a b).run.1) (state.push (.fork a b)) := by
  cases h with
  | nested live => rw [free] at live; contradiction
  | top _ same =>
    have marked : TranscriptFrame.Valid ⟨6,a,b⟩ := ⟨fit,len⟩
    have ask : TranscriptFrame.Valid ⟨2,utf8 "classical child seed",littleEndian 8 64⟩ :=
      ⟨by decide +kernel,by rw [TranscriptFrame.littleEndian_length];decide⟩
    have h₁ := (HayateParent.next dec marked).1
    have h₂ := (HayateParent.next h₁ ask).1
    let d := InputIndexedOracle.block w (HayateChild.seed x.current a b).input 0 64
    have reply : TranscriptFrame.Valid ⟨3,utf8 "classical child seed",List.ofFn d⟩ :=
      ⟨by change (utf8 "classical child seed").length < _; decide +kernel,
        by rw [List.length_ofFn];decide⟩
    have seed (name : String) : values name (HayateChild.seed x.current a b) =
        values name x.current :=
      (values_skip h₁ ask (by decide) name).trans (values_skip dec marked (by decide) name)
    refine .nested rfl fit ?_ ?_ (HayateRustFrames.initialized fit len w x.current).2
    · intro name
      exact (values_skip h₂ reply (by decide) name).trans ((seed _).trans (same name))
    intro name
    change fields name (frames (unpark (absorb (HayateChild.seed x.current a b)
      3 (utf8 "classical child seed") (List.ofFn d)))) = _
    change decoded (HayateChild.seed x.current a b).input at h₂
    rw [unpark,(HayateParent.next h₂ reply).2,List.dropLast_concat,h₂.exact]
    exact (seed name).trans (same name)

theorem Mirrors.finish (h : Mirrors x state) (active : x.parent = some (owner,a))
    (dec : decoded owner.input) (w : World) :
    Mirrors (HayateFlow.join x (NativeTranscript.finishLinkedChild w owner x.current a).run.1.1)
      (state.push .finish) := by
  cases h with
  | top free => rw [free] at active; contradiction
  | nested live fit parked =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (active.symm.trans live))
    have close : TranscriptFrame.Valid ⟨7,a,
        (challengeBytes w x.current (utf8 "classical child finish") 64).run.1.1⟩ :=
      ⟨fit,by rw [NativeTranscript.challenge_length];decide⟩
    exact .top rfl (fun name => (values_skip dec close (by decide) name).trans (parked name))

theorem Mirrors.step (h : Mirrors x state) (seen : Seen enc db x here)
    (ev : Event w x t y xs) : Mirrors y (state.push t) := by
  have dec := (decoded.of seen.frame.2.choose_spec).1
  cases ev with
  | hash | snapshot | parent => exact h
  | append _ _ fit len => exact h.append dec fit len
  | bytes _ n fit len => exact h.draw _ (kept_bytes w dec fit n len).2
  | field _ _ _ fit _ _ rd => exact h.draw _ (values_field dec rd fit)
  | fork _ _ fit len free => exact h.fork dec free fit len w
  | finish _ _ live => exact h.finish live (decoded.of (seen.parent live).2.choose_spec).1 w

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
