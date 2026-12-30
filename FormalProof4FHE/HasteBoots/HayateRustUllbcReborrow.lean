module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDispatch
public import FormalProof4FHE.HasteBoots.HayateRustUllbcResume

@[expose] public section
/-!
# Reborrow a statement slice without changing its address or metadata
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcReborrow

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustPrepared (demo prepared)
open HayateRustSource (sourceBody)
open HayateRustUllbcPublic
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcExecute (invoke)
open HayateRustUllbcExecute (run)
open HayateRustUllbcDispatch
open HayateRustUllbcResume (fixed query advance resume)
open HayateRustUllbcFrame (layout)
open HayateRustUllbcRvalue (step assign borrow)
open HayateRustUllbcStore (replace)
open HayateRustUllbcResume (reply)
open HayateRustUllbcBlock (call)
open HayateRustUllbcExit (leave checked)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {i fuel : Nat}
variable {x : Input} {mem : Heap} {v : Datum}
variable {raw : BasicBlock} {lib : Service} {j k d n t : Nat}
    {before post : Heap} {e : End}
/-- Normalization for a reborrow of argument two with its own
    metadata. This is the instruction used by both slices in the ABI. -/
def reborrow (d t : Nat) : Step :=
  .assign (.slot d t) (.ref .shared (.deref (.slot 2 1800) 1745)
    (.copy (.metadata (.slot 2 1800) 827)))

theorem copied (atSlot : mem (.localSlot 2) = pointer 2 (some n)) :
    step mem (reborrow d t) = some (replace mem (.localSlot d) (pointer 2 (some n))) := by
  have same : borrow mem (.deref (.slot 2 1800) 1745)
      (.copy (.metadata (.slot 2 1800) 827)) = some (pointer 2 (some n),mem) := by
    simp only [borrow,address,Option.bind_eq_bind,Option.bind_some,Address.load,atSlot,
      pointer,Datum.present,Datum.target,HayateRustUllbcMove.take,operand,
      HayateRustUllbcHeap.read,Datum.metadata,Option.pure_def,Nat.le_refl,ite_true]
  simp only [reborrow,step,assign,HayateRustUllbcRvalue.evaluate,same]
  rfl

def block (i j : Nat) := (source i j).getD ⟨j,[],.abort false⟩

def initialSteps (i j k : Nat) (mem : Heap) :=
  (((block i j).body.take k).foldlM step mem).getD mem

def amended (i j k d n : Nat) (mem : Heap) :=
  replace (initialSteps i j k mem) (.localSlot d) (pointer 2 (some n))

def ready (i j k d n : Nat) (mem : Heap) :=
  (((block i j).body.drop (k+1)).foldlM step (amended i j k d n mem)).getD mem
structure Reborrow (i j k d t n : Nat) (mem : Heap) : Prop where
  hit : source i j = some (block i j)
  shape : (block i j).body =
    (block i j).body.take k ++ reborrow d t :: (block i j).body.drop (k+1)
  initial : ((block i j).body.take k).foldlM step mem = some (initialSteps i j k mem)
  slot : initialSteps i j k mem (.localSlot 2) = pointer 2 (some n)
  rest : ((block i j).body.drop (k+1)).foldlM step (amended i j k d n mem) =
    some (ready i j k d n mem)

theorem Reborrow.done (h : Reborrow i j k d t n mem) :
    (block i j).body.foldlM step mem = some (ready i j k d n mem) := by
  rw [h.shape,List.foldlM_append,h.initial]
  simp only [Option.bind_eq_bind,Option.bind_some,List.foldlM_cons,copied h.slot]
  exact h.rest

def complete (lib : Service) (i : Nat) (mem : Heap) (e : End) := do
  let done ← call lib mem e
  leave cleanup (checked i) done e

theorem Reborrow.advanced (h : Reborrow i j k d t n mem) :
    advance lib cleanup i j mem = complete lib i (ready i j k d n mem) (block i j).exit := by
  simp only [advance,h.hit,Option.bind_eq_bind,Option.bind_some,HayateRustUllbcBlock.run,h.done]
  rfl

theorem Reborrow.observed (h : Reborrow i j k d t n mem) :
    query lib i j mem = reply lib (ready i j k d n mem) (block i j).exit := by
  simp only [query,h.hit,Option.bind_eq_bind,Option.bind_some,h.done]
/-- The memory passed to the service after taking the arguments. -/
def held (mem : Heap) (e : End) : Heap :=
  (do
    let .call inv .. := e | none
    let (_,after) ← HayateRustUllbcCall.prepare mem inv
    some after : Option Heap).getD mem

def deliver (next : Check) (decl : Nat) (mem : Heap) (args : List Datum) : Option Reply := do
  let value ← (do
    let values ← args.mapM (deref mem)
    (next decl values).value)
  return ⟨value,[]⟩

theorem three (next : Check) (decl : Nat) {first third : Datum}
    (a : deref mem (pointer 0) = some first) (rows : mem (.allocation 2) = .array x.rows)
    (c : deref mem (pointer 3) = some third) :
    deliver next decl mem [pointer 0,pointer 2 (some x.rows.length),pointer 3] =
      (do return ⟨← (next decl [first,.array x.rows,third]).value,[]⟩) := by
  simp only [deliver,List.mapM_cons,List.mapM_nil,a,slice rows,c,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some]
def verifierRef : Datum :=
  .pointer (.field (.field (.root (.allocation 0)) (.adt 13 none) 1) (.adt 50 none) 0) none

theorem four (next : Check) (decl : Nat) {first second fourth : Datum}
    (a : deref mem (pointer 1) = some first) (b : deref mem verifierRef = some second)
    (rows : mem (.allocation 2) = .array x.rows)
    (d : deref mem (pointer 3) = some fourth) :
    deliver next decl mem [pointer 1,verifierRef,pointer 2 (some x.rows.length),pointer 3] =
      (do return ⟨← (next decl [first,second,.array x.rows,fourth]).value,[]⟩) := by
  simp only [deliver,List.mapM_cons,List.mapM_nil,a,b,slice rows,d,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcReborrow
