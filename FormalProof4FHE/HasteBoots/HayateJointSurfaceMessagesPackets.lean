module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesParts

@[expose] public section
/-! Identify the parent counters and the fields visible at each packed ZeroCheck draw. -/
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
open HayateRustMessages (Note publish printed printed_append)
variable {listen : String → Prop} {ms ns : List Note} {note : Note}
    {rest : List Token} {sample : Buffer} {tag : String}

open HayateRustPrime (Packet firstTag roundTag printed_prefix)
open HayateRustPrime renaming watched → packedLabel
open HayatePackedMessages (Offset Posted first round)
open HayateHadamard (shape)
variable {q : Packet n} {d m i start : ℕ} {limit : n ≤ 68}
    {o : Offset} {body : List Token} {pr : HayateZero.Proof (shape d) n}
theorem Buffer.outer_mono {early late : Buffer} (le : i ≤ j)
    (atFirst : (state.samples ts)[i]? = some early)
    (atLast : (state.samples ts)[j]? = some late) :
    early.outer <+: late.outer := by
  induction ts generalizing state i j with
  | nil => simp [samples] at atFirst
  | cons t ts ih =>
    rw [samples] at atFirst atLast
    split at atFirst
    · rename_i zero
      rw [ite_eq_left zero] at atLast
      exact ih le atFirst atLast
    rename_i ne
    rw [ite_eq_right ne] at atLast
    cases i with
    | zero =>
      cases Option.some.inj atFirst
      exact sample_le (ts := t::ts) (state := early) (j := j) (by rwa [samples,ite_eq_right ne])
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ih (Nat.le_of_succ_le_succ le) atFirst atLast

def Buffer.offset (s : Buffer) : Offset :=
  ⟨(fields firstTag s.outer).length,(fields roundTag s.outer).length⟩

/-- A subrun of the parent log with its initial draw and packet counters. -/
def AtRun (state : Buffer) (ts body : List Token) (start : ℕ) (o : Offset) :=
  ∃ pre post, ts = pre ++ body ++ post ∧ Draws.count pre = start ∧
    (state.final pre).inChild = false ∧ (state.final pre).offset = o

theorem packet_size (q : Packet n) : q.notes.length = n+2 := by
  simp [Packet.notes]

theorem AtRun.read (whereAt : AtRun state ts body start o)
    (out : Emits packedLabel body q.notes) (small : i < n+2)
    (idx : (state.samples ts)[start+i]? = some sample) :
    ∃ xs, o = Buffer.offset (.top xs) ∧
      ∀ tag, packedLabel tag → fields tag sample.outer =
        fields tag xs ++ printed tag (q.notes.take (i+1)) := by
  obtain ⟨pre,post,rfl,rfl,parent,rfl⟩ := whereAt
  rw [samples_at _ _ _ _ (by rw [out.count,packet_size];exact small)] at idx
  obtain ⟨level,visible⟩ := out.read idx
  refine ⟨(state.final pre).outer,rfl,?_⟩
  intro tag watch
  rw [←Buffer.top_eq (level.trans parent),visible tag watch,Buffer.top_eq parent]

theorem Emits.offset (out : Emits packedLabel ts q.notes) (top : state.inChild = false) :
    (state.final ts).offset = state.offset.shift n 1 := by
  have read (name : String) (ok : packedLabel name) := out.finish state name ok
  have a := read firstTag (.inl rfl)
  have b := read roundTag (.inr rfl)
  have keys := printed_prefix q n
  rw [List.take_of_length_le (packet_size q).le] at keys
  rw [List.take_of_length_le (by rw [List.length_ofFn])] at keys
  rw [Buffer.top_eq ((out.level _).trans top),Buffer.top_eq top,keys.1] at a
  rw [Buffer.top_eq ((out.level _).trans top),Buffer.top_eq top,keys.2] at b
  simp [Buffer.offset,Offset.shift,a,b]
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
