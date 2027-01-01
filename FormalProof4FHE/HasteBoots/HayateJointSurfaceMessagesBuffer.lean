module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReviewVisits

@[expose] public section
/-! Replay application messages directly from primitive transcript operations. -/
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


/-- Only application messages are kept. The child has its own fresh
sequence while the parent sequence stays fixed. -/
inductive Buffer where
  | top (xs : Stream)
  | nested (xs ys : Stream)

namespace Buffer

def outer : Buffer → Stream
  | .top xs | .nested xs _ => xs

def inner : Buffer → Stream
  | .top _ => []
  | .nested _ ys => ys

def push (s : Buffer) : Token → Buffer
  | .append a b => match s with
    | .top xs => .top (xs ++ [⟨1,a,b⟩])
    | .nested xs ys => .nested xs (ys ++ [⟨1,a,b⟩])
  | .fork .. => .nested s.outer []
  | .finish => .top s.outer
  | _ => s

def Matches (s : Buffer) (p : Page) :=
  (∀ label, fields label (parent p) = fields label s.outer) ∧
    ∀ label, CleanLabel label → fields label (child p) = fields label s.inner

end Buffer

/-- The inner stream omits the child initialization fields. While a child
is live, both the parked owner and the parent reconstructed from its quote
agree with the saved messages. -/
inductive Mirrors (x : Cursor) : Buffer → Prop where
  | top {root : Stream} (free : x.parent = none) (same : ∀ name, values name x.current = fields name root) :
      Mirrors x (.top root)
  | nested {root extra : Stream} {u : Transcript} {a : Bytes} (live : x.parent = some (u,a)) (fit : a.length < lengthLimit)
      (parked : ∀ name, values name u = fields name root)
      (quote : ∀ name, fields name (frames (unpark u)) = fields name root)
      (same : ∀ name, CleanLabel name → values name x.current = fields name extra) :
      Mirrors x (.nested root extra)

variable {state : Buffer}

theorem Mirrors.initial (top : x.parent = none) :
    Mirrors x (.top (frames x.current.input)) := .top top (fun _ => rfl)

theorem fields_snoc (xs : Stream) (a b : Bytes) (name : String) :
    fields name (xs ++ [⟨1,a,b⟩]) =
      fields name xs ++ (if a = utf8 name then [b] else []) := by
  by_cases eq : a = utf8 name <;> simp [fields,List.filterMap_append,eq]

theorem Mirrors.append (h : Mirrors x state) (dec : decoded x.current.input)
    (fit : a.length < lengthLimit) (len : b.length < lengthLimit) :
    Mirrors (HayateFlow.message x a b) (state.push (.append a b)) := by
  cases h with
  | top free same =>
    refine .top free (fun name => ?_)
    rw [fields_snoc,←same]
    exact values_append dec fit len name
  | nested live size parked quote same =>
    refine .nested live size parked quote (fun name clean => ?_)
    rw [fields_snoc,←same name clean]
    exact values_append dec fit len name

theorem Mirrors.draw (h : Mirrors x state) (n : ℕ) (kept : ∀ name, values name s = values name x.current) :
    Mirrors (HayateFlow.drawn x s n) state := by
  cases h with
  | top free same => exact .top free (fun name => (kept _).trans (same name))
  | nested live size parked quote same =>
    exact .nested live size parked quote (fun name clean => (kept _).trans (same name clean))

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
