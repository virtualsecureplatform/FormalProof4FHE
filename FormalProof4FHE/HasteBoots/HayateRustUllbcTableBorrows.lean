module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableRoots

@[expose] public section
/-!
# Recover the borrowed table and slice metadata from the two reborrows
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableBorrows

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source)
open HayateRustUllbcWorkerInputs (Plan)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcStack (handler)
open HayateRustUllbcDriver (Handler Receipt Next block invoke)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request prepare)
open HayateRustUllbcTableInput
open HayateRustUllbcRvalue (step assign)
open HayateRustUllbcMove (take)
open HayateRustUllbcStore (write)
open HayateRustUllbc (Value)
open HayateRustUllbcDriver (call)
open HayateRustUllbcExit (leave)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbcGuards (keeps avoids separate)
open HayateRustUllbcSeparate (taking writing kept)
open HayateRustUllbcTableRange (interval borrowed rangeMem measured converted)
open HayateRustUllbc (Aggregate)
open HayateRustUllbcConditions (source_mem)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcTableSize (Size cases_table at_batch)
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcTableState (early)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcTableRoots (Same fixed)
open HayateRustUllbcRvalue (evaluate ascribe)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {n j i k d fuel depth : Nat}
    {mem after out : Heap} {s t : S} {req : Request} {inv : Invocation} {bb : BasicBlock}
    {p : Local} {orders : Order S} {env h : Handler S} {cleanup : Dispose}
    {a b : Address} {xs : List Datum} {r : Next S} {ev : Option Receipt}
variable {m b₀ init : Heap} {v : Datum} {base : Root}
variable {x y : Nat}
def captureFirst : Step := .assign (.slot 10 74036)
  (.ref .shared (.deref (.slot 1 73996) 65129) (.lit .unit 1353))

def captureSlice : Step := .assign (.slot 11 44725)
  (.ref .shared (.deref (.slot 2 30710) 30708) (.copy (.metadata (.slot 2 30710) 827)))
theorem saved_first (first : mem (.localSlot 1) = .pointer a none) :
    step mem captureFirst = some (replace mem (.localSlot 10) (.pointer a none)) := by
  have ptr : HayateRustUllbcHeap.address mem (.deref (.slot 1 73996) 65129) = some a := by
    change ((mem (.localSlot 1)).present.bind Datum.target) = _
    rw [first]
    rfl
  simp only [captureFirst,step,assign,evaluate,borrow,ptr,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem reborrow {dst src ty dest inner word : Nat}
    (second : mem (.localSlot src) = .pointer b (some n)) :
    step mem (.assign (.slot dst dest) (.ref .shared (.deref (.slot src ty) inner)
      (.copy (.metadata (.slot src ty) word)))) =
      some (replace mem (.localSlot dst) (.pointer b (some n))) := by
  have ptr : HayateRustUllbcHeap.address mem (.deref (.slot src ty) inner) =
      some (.slice b n) := by
    change ((mem (.localSlot src)).present.bind Datum.target) = _
    rw [second]
    rfl
  have md : take mem (.copy (.metadata (.slot src ty) word)) = some (.bits n,mem) := by
    have val : read mem (.metadata (.slot src ty) word) = some (.bits n) := by
      change Address.load mem (.metadata (.root (.localSlot src))) = _
      simp only [Address.load,second,Datum.present,Datum.metadata,Option.bind_eq_bind,Option.bind_some]
      rfl
    change (read mem _).bind _ = _
    rw [val]
    rfl
  simp only [step,assign,evaluate,borrow,ptr,md,Option.bind_eq_bind,Option.bind_some,
    Nat.le_refl,ite_true]
  rfl

theorem saved_slice (second : mem (.localSlot 2) = .pointer b (some n)) :
    step mem captureSlice = some (replace mem (.localSlot 11) (.pointer b (some n))) :=
  reborrow second
theorem needs_slice (ran : step mem captureSlice = some out) :
    ∃ b n, mem (.localSlot 2) = .pointer b (some n) := by
  obtain ⟨⟨_,_⟩,rhs,_⟩ := Option.bind_eq_some_iff.mp ran
  rw [evaluate,borrow] at rhs
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp rhs
  obtain ⟨_,md,_⟩ := Option.bind_eq_some_iff.mp more
  have present := HayateRustUllbcMove.original md
  change Address.load mem (.metadata (.root (.localSlot 2))) = _ at present
  rw [Address.load,Address.load] at present
  cases val : mem (.localSlot 2) <;> rw [val] at present <;> try contradiction
  rename_i addr size
  cases size
  · contradiction
  exact ⟨_,_,rfl⟩
def start (mem : Heap) :=
  replace (replace (replace mem (.localSlot 6) .vacant) (.localSlot 9) .vacant) (.localSlot 10) .vacant

def mid (mem : Heap) (a : Address) :=
  replace (replace (start mem) (.localSlot 10) (.pointer a none)) (.localSlot 11) .vacant

def captures (a b : Address) (n : Nat) :=
  Datum.data 1222 none [.pointer a none, .pointer b (some n),
    .pointer (.root (.localSlot 3)) none,.pointer (.root (.localSlot 4)) none]

def filled (mem : Heap) (a b : Address) (n : Nat) :=
  let ready := replace (mid mem a) (.localSlot 11) (.pointer b (some n))
  (batchBlock.body.drop 6).foldlM step ready

theorem complete (first : mem (.localSlot 1) = .pointer a none)
    (second : mem (.localSlot 2) = .pointer b (some n)) :
    batchBlock.body.foldlM step mem = filled mem a b n := by
  change (step (start mem) captureFirst).bind _ = _
  rw [saved_first (mem := start mem) first,Option.bind_some]
  change (step (mid mem a) captureSlice).bind _ = _
  rw [saved_slice (mem := mid mem a) second]
  rfl

theorem operands (first : mem (.localSlot 1) = .pointer a none)
    (body : batchBlock.body.foldlM step mem = some out) :
    ∃ b n, mem (.localSlot 2) = .pointer b (some n) ∧
      out (.localSlot 9) = captures a b n ∧ Same mem out := by
  have copy := body
  change (step (start mem) captureFirst).bind _ = _ at copy
  rw [saved_first (mem := start mem) first,Option.bind_some] at copy
  change (step (mid mem a) captureSlice).bind _ = _ at copy
  obtain ⟨_,saved,_⟩ := Option.bind_eq_some_iff.mp copy
  obtain ⟨b,n,slot⟩ := needs_slice saved
  have second : mem (.localSlot 2) = .pointer b (some n) := slot
  rw [complete first second] at body
  cases body
  refine ⟨_,_,second,rfl,?_⟩
  apply Same.of_parts <;> try rfl
  intro root off
  cases root <;> first | rfl | contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableBorrows
