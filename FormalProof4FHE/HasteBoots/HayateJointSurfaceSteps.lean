module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceScope

@[expose] public section
/-! Follow the same successful leaf invocations on the two sides of the projected call. This retains the input adapter, profile hash, transcript creation and setup checks. -/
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

/-- A finite sequence of foreign operations, with the actual states and calls
selected by the Rust control flow. -/
inductive Steps (m : Model α) (fx : Effects α S) : S → S → Prop
  | nil (x : S) : Steps m fx x x
  | cons {name : String} {c : Call α} {x y z : S} (ordinary : name ≠ verifyProjected)
      (result : m.primitive name c) (step : fx.leaf name c x y)
      (tail : Steps m fx y z) : Steps m fx x z

namespace Steps

theorem trans (l : Steps m fx x y) (r : Steps m fx y z) : Steps m fx x z := by
  induction l with
  | nil => exact r
  | cons a b c _ ih => exact .cons a b c (ih r)

theorem single {name : String} (other : name ≠ verifyProjected)
    (result : m.primitive name a) (event : fx.leaf name a x y) : Steps m fx x y :=
  .cons other result event (.nil _)

theorem foreign {name : String} (other : name ≠ verifyProjected)
    (h : Run library m fx (.foreign name) a x y) : Steps m fx x y :=
  single other h.returns.primitive_call (leaf h)

theorem adapters (h : Adapts m fx x y) : Steps m fx x y := by
  obtain ⟨u,one,two⟩ := h
  apply trans (y := u)
  · rcases one with rfl | ⟨_,call⟩
    · exact nil _
    exact foreign (by decide +kernel) call
  rcases two with rfl | ⟨_,call⟩
  · exact nil _
  exact foreign (by decide +kernel) call

theorem start {bundle key data proof : Value α}
    (h : BoundFront m fx k bundle key data proof x y) : Steps m fx x y := by
  obtain ⟨_,_,_,_,_,_,_,_,chain⟩ := h
  exact Scope.chain nil trans single chain (Scope.front k)

end Steps

theorem Span.Valid.steps (ok : f.Valid m fx b k) : Steps m fx f.start f.beforePCS := by
  have init := Scope.chain Steps.nil Steps.trans Steps.single ok.first (Scope.first b k)
  have middle := Scope.child Steps.nil Steps.trans Steps.single ok.compare (Scope.compare b k)
  have last := Scope.chain Steps.nil Steps.trans Steps.single ok.stages (Scope.stages b k)
  exact init.trans (middle.trans (last.trans (Steps.foreign (by decide +kernel) ok.check)))

theorem Trace.Accepted.steps (ok : e.Accepted m fx s a x y) :
    Steps m fx x e.left.beforePCS ∧ Steps m fx e.left.stop e.right.beforePCS := by
  rw [← ok.next]
  exact ⟨(Steps.adapters ok.adapters).trans ((Steps.start ok.front).trans ok.rotation.steps),
    ok.switching.steps⟩

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
