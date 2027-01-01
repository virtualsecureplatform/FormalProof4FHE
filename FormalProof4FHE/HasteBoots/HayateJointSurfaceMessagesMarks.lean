module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesLine

@[expose] public section
/-! Check parent operations without reading any challenge replies or message payloads. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option exponentiation.threshold 1024

open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustTokens (Token)
open HayatePayload (Stream fields)
open HayatePackedMessages (Offset)
open HayateRustPrime (firstTag roundTag)
open HayateRustGkr (multiplicities)
namespace Caller.Messages
open Accounting (spent spent_append queries)
variable {key : String} {ts us vs pre post body : List Token} {t : Token}
    {d m r e n s slot h : ℕ} {root page : Stream} {a b data : Bytes}
    {state : Buffer} {o : Offset}
/-- Keep only draws and the two packed message labels. A nested call,
an identity draw or an unexpected reserved label is a hard boundary. -/
inductive Mark where
  | draw | matrix | row | boundary
deriving DecidableEq

def mark (key : String) : Token → Option Mark
  | .append label _ =>
      if label = utf8 multiplicities ∨ label = utf8 key then some .boundary
      else if label = utf8 firstTag then some .matrix
      else if label = utf8 roundTag then some .row else none
  | .bytes .. => some .draw
  | .field label _ _ => if label = HayateFlow.identity then some .boundary else some .draw
  | _ => some .boundary

def marks (key : String) (ts : List Token) := ts.filterMap (mark key)

theorem marks_append (key : String) (ts us : List Token) :
    marks key (ts ++ us) = marks key ts ++ marks key us :=
  List.filterMap_append

theorem marks_one (valid : Mark.boundary ∉ marks key [t]) :
    Line key [t] ((marks key [t]).count .draw) ((marks key [t]).count .matrix)
      ((marks key [t]).count .row) := by
  cases t with
  | append a b =>
    by_cases bad : a = utf8 multiplicities ∨ a = utf8 key
    · simp [marks,mark,bad] at valid
    obtain ⟨no,other⟩ := not_or.mp bad
    have note := Line.tell a b no other
    by_cases first : a = utf8 firstTag
    · have different : a ≠ utf8 roundTag := by rw [first];decide +kernel
      rw [ite_eq_left first,ite_eq_right different] at note
      simp only [marks,List.filterMap_cons,mark,ite_eq_right bad,ite_eq_left first]
      exact note
    by_cases later : a = utf8 roundTag
    · rw [ite_eq_right first,ite_eq_left later] at note
      simp only [marks,List.filterMap_cons,mark,ite_eq_right bad,ite_eq_right first,
        ite_eq_left later]
      exact note
    rw [ite_eq_right first,ite_eq_right later] at note
    simp only [marks,List.filterMap_cons,mark,ite_eq_right bad,ite_eq_right first,
      ite_eq_right later]
    exact note
  | field a n zs =>
    by_cases closed : a = HayateFlow.identity
    · simp [marks,mark,closed] at valid
    simp only [marks,List.filterMap_cons,mark,ite_eq_right closed]
    exact Line.field closed n zs
  | bytes a n b => exact Line.bytes a b n
  | _ => simp [marks,mark] at valid

theorem marks_line (valid : Mark.boundary ∉ marks key ts) :
    Line key ts ((marks key ts).count .draw) ((marks key ts).count .matrix)
      ((marks key ts).count .row) := by
  induction ts with
  | nil => exact Line.nil key
  | cons t ts ih =>
    rw [show t :: ts = [t] ++ ts from rfl,marks_append] at valid ⊢
    rw [List.mem_append] at valid
    obtain ⟨first,more⟩ := not_or.mp valid
    simp only [List.count_append]
    exact (marks_one first).join (ih more)
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
