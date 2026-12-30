module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableFrames

@[expose] public section
/-!
# Identify the table callback heap from its source arguments and word parameters
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackFrame

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace write)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcDriver (Handler Receipt Next block invoke run call)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcRvalue (step assign borrow)
open HayateRustUllbcMove (take)
open HayateRustUllbcStack (handler Frame Imports)
open HayateRustUllbcParallel (accepted)
open HayateRustUllbcTableBorrows (captures)
open HayateRustUllbcTableEnvironment (Bound args)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcPrivateImage (Words)
open HayateRustCalls (Call)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {i j k n len x y u gas d fuel depth : Nat} {a b : Address}
    {mem host after post out init : Heap} {c : Call α} {xs : List Datum}
    {s t : S} {r : Next S} {ans : Reply} {lib : Imports S} {cleanup : Dispose}
    {req : Request} {inv : Invocation} {ev : Option Receipt}
def invokeBlock := tableCallback.ullbc.blocks[0]'(by decide +kernel)
def returnBlock := tableCallback.ullbc.blocks[1]'(by decide +kernel)

theorem positions :
    source tableCallback.id 0 = some invokeBlock ∧ source tableCallback.id 2 = some returnBlock :=
  ⟨rfl,rfl⟩

def install (mem : Heap) (a b : Address) (len x y : Nat) :=
  let cl := captures (address push a) (address push b) len
  replace (replace (replace mem (.localSlot 9) cl) (.localSlot 3) (.bits x)) (.localSlot 4) (.bits y)
theorem overwrite {r : Root} {v : Datum} (h : host r = v) : replace host r v = host := by
  funext p
  unfold replace
  split
  · subst p
    exact h.symm
  · rfl

theorem fixed (bound : Bound mem xs host)
    (arity : xs.length = (sourceBody tablePaths.id).arity)
    (word : Words tablePaths.id c xs) :
    ∃ a b len x y, xs = [.pointer a none,.pointer b (some len),.bits x,.bits y] ∧
      x < 2^64 ∧ y < 2^64 ∧ c.arg 2 = .word x ∧ c.arg 3 = .word y ∧
      install host a b len x y = host := by
  obtain ⟨a,b,len,first,second,closure⟩ := bound.closure
  obtain ⟨x,small,third,three⟩ := word 2 (by decide +kernel) (by decide +kernel)
  obtain ⟨y,less,fourth,four⟩ := word 3 (by decide +kernel) (by decide +kernel)
  have eq : xs = [.pointer a none,.pointer b (some len),.bits x,.bits y] := by
    apply List.ext_getElem?
    intro k
    match k with
    | 0 => exact first
    | 1 => exact second
    | 2 => exact third
    | 3 => exact fourth
    | k+4 =>
      rw [List.getElem?_eq_none (by change xs.length ≤ k+4; rw [arity]; exact Nat.le_add_left _ _)]
      exact (List.getElem?_eq_none (Nat.le_add_left _ _)).symm
  have at₃ : host (.localSlot 3) = .bits x := bound.same.arguments arity third
  have at₄ : host (.localSlot 4) = .bits y := bound.same.arguments arity fourth
  refine ⟨_,_,_,_,_,eq,small,less,three,four,?_⟩
  rw [install,overwrite closure,overwrite at₃,overwrite at₄]
def start (host : Heap) (a b : Address) (len x y k : Nat) :=
  enter tableCallback.id (install host a b len x y) (args k)

def first (mem : Heap) :=
  ((invokeBlock.body.take 12).foldlM step mem).getD mem

def twice (a : Address) := address push (address push a)

theorem slice_loaded (host : Heap) (a b : Address) (len x y k : Nat) :
    let m := start host a b len x y k
    (invokeBlock.body.take 12).foldlM step m = some (first m) ∧
      first m (.localSlot 10) = .pointer (twice b) (some len) := by
  exact ⟨rfl,rfl⟩

def reborrow : Step :=
  .assign (.slot 5 30710) (.ref .shared (.deref (.slot 10 43438) 30708)
    (.copy (.metadata (.slot 10 43438) 827)))
theorem borrowed (second : mem (.localSlot 10) = .pointer b (some n)) :
    step mem reborrow = some (replace mem (.localSlot 5) (.pointer b (some n))) :=
  HayateRustUllbcTableBorrows.reborrow second
def staged (host : Heap) (a b : Address) (len x y k : Nat) :=
  replace (first (start host a b len x y k)) (.localSlot 5) (.pointer (twice b) (some len))

def final (host : Heap) (a b : Address) (len x y k : Nat) :=
  let m := staged host a b len x y k
  ((invokeBlock.body.drop 13).foldlM step m).getD m

theorem evaluated (host : Heap) (a b : Address) (len x y k : Nat) :
    invokeBlock.body.foldlM step (start host a b len x y k) =
      some (final host a b len x y k) := by
  have ptr := (slice_loaded host a b len x y k).2
  change (step (first (start host a b len x y k)) reborrow).bind _ = _
  rw [borrowed ptr]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackFrame
