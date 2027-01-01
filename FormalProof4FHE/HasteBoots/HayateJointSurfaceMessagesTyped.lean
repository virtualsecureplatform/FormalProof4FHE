module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesEmits

@[expose] public section
/-! Erase only the typed challenge markers while keeping the bytes posted before each draw. -/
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


variable {values : List ℕ}

theorem Buffer.append (s : Buffer) (a b : Bytes) :
    (s.push (.append a b)).inChild = s.inChild ∧
      (s.push (.append a b)).current = s.current ++ [⟨1,a,b⟩] := by
  cases s <;> exact ⟨rfl,rfl⟩

theorem Emits.prepend (emit : Emits listen ts ms) (a b : Bytes) :
    ∀ t ∈ Token.append a b :: ts, interior t := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl|tail
  · exact True.intro
  exact emit.clean _ tail

theorem Emits.skip (emit : Emits listen ts ms) (miss : ∀ tag, listen tag → a ≠ utf8 tag)
    (b : Bytes) : Emits listen (.append a b :: ts) ms := by
  have eq (s : Buffer) (tag) (ok : listen tag) :
      fields tag (s.push (.append a b)).current = fields tag s.current := by
    rw [(s.append a b).2,fields_snoc,ite_eq_right (miss tag ok),List.append_nil]
  refine ⟨?_,fun s => (emit.level _).trans (s.append a b).1,?_,?_,emit.prepend a b⟩
  · simpa [Draws.count,Draws.cost] using emit.count
  · intro s tag ok
    exact (emit.finish _ _ ok).trans (by rw [eq _ _ ok])
  intro s j v idx
  change ((s.push (.append a b)).samples ts)[j]? = some v at idx
  obtain ⟨pos,seen⟩ := emit.read idx
  exact ⟨pos.trans (s.append a b).1,fun tag ok => (seen _ ok).trans (by rw [eq _ _ ok])⟩

theorem Emits.field (ne : a ≠ HayateFlow.identity) (n : ℕ) (values : List ℕ) :
    Emits listen [.field a n values] [none] := by
  refine ⟨by simp [Draws.count,Draws.cost,ne],fun _ => rfl,?_,?_,by simpa [interior] using ne⟩
  · intro s _ _
    exact (List.append_nil _).symm
  intro s j v idx
  rw [Buffer.samples,Draws.cost,ite_eq_right ne,ite_eq_right one_ne_zero,Buffer.samples] at idx
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp idx
  have zero : j = 0 := by simpa using bound
  subst j
  cases eq
  exact ⟨rfl,fun _ _ => (List.append_nil _).symm⟩

theorem Emits.coin (ne : a ≠ HayateFlow.identity) (values : List ℕ) :
    Emits CleanLabel (Feedback.coin a values) [none] := by
  have base : Emits CleanLabel [.field a 6 values] [none] := .field ne _ _
  exact ((base.skip (a := utf8 "extension basis") (fun _ clean => clean.2.2.2.2.2) _).skip
    (a := utf8 "field challenge kind") (fun _ clean => clean.2.2.2.2.1) _).skip
      (a := utf8 "typed request kind") (fun _ clean => clean.2.2.2.1) _

theorem Emits.prime (ne : a ≠ HayateFlow.identity) (n : ℕ) (values : List ℕ) :
    Emits HayateRustPrime.watched (Feedback.prime a n values) [none] := by
  have base : Emits HayateRustPrime.watched [.field a n values] [none] := .field ne _ _
  exact (base.skip (a := utf8 "field challenge kind")
    (fun _ ok => (HayateRustPrime.clean ok).2.2.2.2.1) _).skip
      (a := utf8 "typed request kind") (fun _ ok => (HayateRustPrime.clean ok).2.2.2.1) _

theorem Emits.tell (emit : Emits listen ts [none]) (a b : Bytes) :
    Emits listen (.append a b :: ts) [some (a,b)] := by
  have eq (s : Buffer) (tag : String) :
      fields tag (s.push (.append a b)).current =
        fields tag s.current ++ printed tag [some (a,b)] := by
    rw [(s.append a b).2,fields_snoc]
    by_cases same : a = utf8 tag <;> simp [printed,HayateRustMessages.select,same]
  refine ⟨?_,fun s => (emit.level _).trans (s.append a b).1,?_,?_,emit.prepend a b⟩
  · simpa [Draws.count,Draws.cost] using emit.count
  · intro s tag ok
    change fields tag ((s.push (.append a b)).final ts).current = _
    rw [emit.finish _ _ ok,show printed tag [none] = [] by rfl,List.append_nil,eq]
  intro s j v idx
  change ((s.push (.append a b)).samples ts)[j]? = some v at idx
  obtain ⟨pos,seen⟩ := emit.read idx
  refine ⟨pos.trans (s.append a b).1,?_⟩
  intro tag ok
  rw [seen tag ok,List.take_succ_cons,List.take_nil,List.take_succ_cons,List.take_nil,
    show printed tag [none] = [] by rfl,List.append_nil,eq]

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
