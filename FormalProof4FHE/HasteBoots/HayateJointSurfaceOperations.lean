module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSteps

@[expose] public section
/-! Collect the ordered transcript tokens and oracle addresses from ordinary method calls. The interpretation is local to one invocation and its two machine states. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate handoffId keyId keySlot mainSlot)
open HayateRustVerifiers (role params setup packet gates opening comparisons head beforeOpening
  finish offset configId countId compareId checkId openId program Present from_path)

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {s : Surface} {x y z : S}
open HayateRustTokens (Token)
open Wire (Bytes)
open InputIndexedOracle (World)
variable {e : Trace α S} {f : Span α S} {w : World}
    {ts us : List Token} {xs ys : List Bytes}
    {view : S → HayateFlow.Cursor}
open HayateRustFrames (misses)
open NativeBatch (parentLabel)
open HayateRustTokens (Token)


/-- The labels emitted by a single method, including the input to a field
draw and the separate receipt for the consumed bytes. -/
abbrev Emission (α S : Type) :=
  String → Call α → S → S → List Token → List Bytes → Prop

variable {out : Emission α S}

structure Interprets (m : Model α) (fx : Effects α S) (out : Emission α S)
    (view : S → HayateFlow.Cursor) (w : World) : Prop where
  emit : ∀ name c x y, name ≠ verifyProjected → m.primitive name c → fx.leaf name c x y →
    ∃ ts xs, out name c x y ts xs
  event : ∀ name c x y ts xs, name ≠ verifyProjected → m.primitive name c →
    fx.leaf name c x y → out name c x y ts xs →
    HayateRustTokens.Trace w (view x) ts (view y) xs ∧ ∀ t ∈ ts, misses parentLabel t

inductive History (m : Model α) (fx : Effects α S) (out : Emission α S) :
    S → S → List Token → List Bytes → Prop
  | nil (x : S) : History m fx out x x [] []
  | cons {name : String} {c : Call α} {x y z : S} {ts us : List Token} {xs ys : List Bytes}
      (ordinary : name ≠ verifyProjected) (result : m.primitive name c)
      (call : fx.leaf name c x y) (sent : out name c x y ts xs)
      (tail : History m fx out y z us ys) : History m fx out x z (ts ++ us) (xs ++ ys)

theorem Steps.record (h : Steps m fx x y) (sem : Interprets m fx out view w) :
    ∃ ts xs, History m fx out x y ts xs := by
  induction h with
  | nil => exact ⟨_,_,.nil _⟩
  | cons other result call _ ih =>
    obtain ⟨ts,xs,send⟩ := sem.emit _ _ _ _ other result call
    obtain ⟨_,_,tail⟩ := ih
    exact ⟨_,_,.cons other result call send tail⟩

namespace History

theorem append (one : History m fx out x y ts xs) (two : History m fx out y z us ys) :
    History m fx out x z (ts ++ us) (xs ++ ys) := by
  induction one with
  | nil => exact two
  | cons a b c d _ ih =>
    rw [List.append_assoc,List.append_assoc]
    exact .cons a b c d (ih two)

theorem trace (h : History m fx out x y ts xs) (sem : Interprets m fx out view w) :
    HayateRustTokens.Trace w (view x) ts (view y) xs ∧ ∀ t ∈ ts, misses parentLabel t := by
  induction h with
  | nil => exact ⟨.nil _,by simp⟩
  | cons other result call send _ ih =>
    obtain ⟨front,clean⟩ := sem.event _ _ _ _ _ _ other result call send
    exact ⟨front.append ih.1,fun t mem => (List.mem_append.mp mem).elim (clean t) (ih.2 t)⟩

end History

theorem Trace.Accepted.record (ok : e.Accepted m fx s a x y)
    (sem : Interprets m fx out view w) :
    ∃ ts xs us ys, History m fx out x e.left.beforePCS ts xs ∧
      History m fx out e.left.stop e.right.beforePCS us ys := by
  obtain ⟨_,_,left⟩ := ok.steps.1.record sem
  obtain ⟨_,_,right⟩ := ok.steps.2.record sem
  exact ⟨_,_,_,_,left,right⟩

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
