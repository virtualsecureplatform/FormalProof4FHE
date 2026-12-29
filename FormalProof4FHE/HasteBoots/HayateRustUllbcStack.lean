module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCallees
public import FormalProof4FHE.HasteBoots.HayateRustUllbcReturnHeap

@[expose] public section
/-!
# Run private source bodies recursively with actual moved arguments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStack

open HayateRustSource (sourceBody count siteHooks)
open HayateRustUllbcHeap (Heap Datum Address)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcDriver (run Handler)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcExit (Dispose checked success)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcMirror (enter)
open HayateRustUllbcWriteback (reply reply_iff)
open HayateRustUllbcRelocate (value push)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustMir (SiteRef)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k u fuel depth : Nat} {s t : S} {cleanup : Dispose}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {mem final after : Heap} {values : List Datum} {ref : SiteRef}
abbrev Child (S : Type) := Nat → S → Heap → List Datum → Option (Reply × S)
abbrev Imports (S : Type) := Child S → Handler S

/-- Resolve the method on the evaluated request before dispatching.
    Imported higher-order functions can call back into the same evaluator. -/
def dispatch (lib : Imports S) (child : Child S) : Handler S := fun i j s mem req =>
  match implementation i j req.func with
  | some k => child k s mem req.values
  | none => lib child i j s mem req

/-- Each private call gets a fresh frame, the actual moved arguments,
    the current library state and one fewer level of nesting. Exhaustion,
    an invalid return or an escaping local fails the call. Rust Err
    returns normally so the parent can handle it. -/
def children (lib : Imports S) (cleanup : Dispose) (fuel : Nat) : Nat → Child S
  | 0 => fun _ _ _ _ => none
  | depth+1 => fun i s mem values =>
    if i < count ∧ values.length = (sourceBody i).arity then do
      let (post,t) ← run (dispatch lib (children lib cleanup fuel depth)) cleanup
        i fuel (some 0) (enter i mem values) s
      let ans ← reply i mem values post
      return (ans,t)
    else none

variable {lib : Imports S}

def handler (lib : Imports S) (cleanup : Dispose) (fuel depth : Nat) : Handler S :=
  dispatch lib (children lib cleanup fuel depth)

structure Frame (lib : Imports S) (cleanup : Dispose) (fuel depth i : Nat)
    (s : S) (mem : Heap) (values : List Datum) (final : Heap) (ans : Reply) (t : S) : Prop where
  top : i < count
  arity : values.length = (sourceBody i).arity
  executed : run (handler lib cleanup fuel depth) cleanup i fuel (some 0)
    (enter i mem values) s = some (final,t)
  returned : reply i mem values final = some ans

theorem child_iff :
    children lib cleanup fuel (depth+1) i s mem values = some (ans,t) ↔
      ∃ final, Frame lib cleanup fuel depth i s mem values final ans t := by
  rw [children]
  constructor
  · intro ok
    dsimp only at ok
    split at ok
    · rename_i h
      obtain ⟨⟨post,st⟩,ran,done⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨r,ret,eq⟩ := Option.bind_eq_some_iff.mp done
      cases eq
      exact ⟨post,h.1,h.2,ran,ret⟩
    · contradiction
  · rintro ⟨post,valid⟩
    have h := valid.executed
    unfold handler at h
    simp only [valid.top,valid.arity,and_self,ite_true,h,Option.bind_eq_bind,
      Option.bind_some,valid.returned,pure]

theorem internal (toBody : implementation i j req.func = some k) :
    handler lib cleanup fuel depth i j s mem req =
      children lib cleanup fuel depth k s mem req.values := by
  rw [handler,dispatch,toBody]

theorem foreign (toLib : implementation i j req.func = none) :
    handler lib cleanup fuel depth i j s mem req =
      lib (children lib cleanup fuel depth) i j s mem req := by
  rw [handler,dispatch,toLib]

theorem internal_iff (toBody : implementation i j req.func = some k) :
    handler lib cleanup fuel depth i j s mem req = some (ans,t) ↔
      ∃ d final, depth = d+1 ∧ Frame lib cleanup fuel d k s mem req.values final ans t := by
  rw [internal toBody]
  cases depth with
  | zero => simp [children]
  | succ => simp only [child_iff,Nat.succ.injEq,exists_comm (α := Nat) (β := Heap),
      exists_eq_left']
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStack
