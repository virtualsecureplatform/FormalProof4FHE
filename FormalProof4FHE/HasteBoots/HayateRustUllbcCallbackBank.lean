module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUnitSites

@[expose] public section
/-!
# Derive all five verify_table_group arguments from the projected callback registers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackBank

open HayateRustSource
open HayateRustMir (Instruction SiteRef)
open HayateRustCalls (Call Model Value)
open HayateRustLocals (Term)
open HayateRustCells (Bank Cell compute)
open HayateRustFrozen (initial assign calculate)
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcPhases (instructions)
open HayateRustUllbcTableInput (lengthBlock rangeBlock batchBlock endBlock)
open HayateRustUllbcTableSize (cases_table)
open HayateRustUllbcHeap (Heap)
open HayateRustUllbcDriver (Handler Next block)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcTableBank (origin atOp groups closure next_bank stored)
open HayateRustUllbcTableState (early)
open HayateRustUllbcReplay (completed)
open HayateRustMir (Poll)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcTableSize (at_batch)
open HayateRustMarshal (Powers store)
open HayateRustReturnValues (source prepare target privateInput)
open HayateRustIsolation (detached)
open HayateRustUllbcCallbackFrame (invokeBlock returnBlock)
open HayateRustUllbcPhases (phases Phase)
open HayateRustUllbcExit (leave checked)
open HayateRustUllbcBranchReads (Agrees return_tag)
open HayateRustMir (Register)
open HayateRustUllbcTableState (noTrailer)
open HayateRustUllbcTableBank (independent same_write)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {m : Model α} {a : Call α} {b : Bank α} {bb : BasicBlock}
    {i k n : Nat} {op : Instruction} {e : Term} {prev : Value α} {pc : Option Nat}
    {h : Handler S} {cleanup : Dispose} {mem : Heap} {s : S} {r : Next S}
variable {job ref : SiteRef} {how : Poll} {d : Nat}
variable {free : Call α} {pow : Powers α}
variable {j : Nat} {q : Phase} {rhs : HayateRustMir.Rhs} {out : Heap} {reg : Register}
variable {c : Call α}
/-- Symbolic execution up to the private call at instruction 21. -/
def atStep (m : Model α) (c : Call α) : Nat → Bank α
  | 0 => initial tableCallback.registers c
  | k+1 =>
    let prev := atStep m c k
    match (instructions tableCallback.id invokeBlock)[k]? with
    | some op => assign m c op (tableCallback.registers.write 0 k) prev (.fields [])
    | none => prev

theorem independent_reads :
    (List.range (instructions tableCallback.id invokeBlock).length).all
      (fun k => (tableCallback.registers.write 0 k).all independent) = true := by
  decide +kernel
theorem advance (pos : (instructions tableCallback.id invokeBlock)[k]? = some op) :
    assign m a op ((registers tableCallback.id).write 0 k) (atStep m a k) prev =
      atStep m a (k+1) := by
  have ok := List.all_eq_true.mp independent_reads k
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  conv => rhs; rw [atStep,pos]
  have eq : registers tableCallback.id = tableCallback.registers := rfl
  rw [eq]
  unfold assign
  cases step : tableCallback.registers.write 0 k with
  | none => rfl
  | some e =>
    rw [step] at ok
    simp only [Option.bind_some,same_write (show independent e = true from ok)]
def group : SiteRef := ⟨1,0,0⟩

def arguments (a : Call α) (k : Nat) : List (Cell α) :=
  [.plain (a.arg 0),.plain (a.arg 1),.plain (a.arg 2),.plain (a.arg 3),.plain (.word k)]

theorem fetched (held : c.arg 0 = .fields [a.arg 0,a.arg 1,a.arg 2,a.arg 3])
    (ticket : c.arg 1 = .fields [.word k]) :
    source m tableCallback.id c (atStep m c 21) group = arguments a k := by
  change [Cell.plain ((c.arg 0).get 0),.plain ((c.arg 0).get 1),
    .plain ((c.arg 0).get 2),.plain ((c.arg 0).get 3),.plain ((c.arg 1).get 0)] = _
  rw [held,ticket]
  rfl

def packed (a : Call α) (k : Nat) (free : Call α) :=
  store (store (store (store (store free 0 (a.arg 0)) 1 (a.arg 1)) 2 (a.arg 2))
    3 (a.arg 3)) 4 (.word k)

theorem prepared (held : c.arg 0 = .fields [a.arg 0,a.arg 1,a.arg 2,a.arg 3])
    (ticket : c.arg 1 = .fields [.word k]) :
    prepare pow m tableCallback.id c (atStep m c 21) group free =
      some (packed a k free,[]) := by
  have no : ¬privateInput (target tableCallback.id group) := by
    change ¬(tableWorker.id = variablePoint.id ∨ tableWorker.id = quadraticSteps.id)
    decide +kernel
  simp only [prepare,fetched held ticket,no,false_implies,ite_true]
  rfl

theorem delivered (a free : Call α) (n : Nat) :
    (∀ k, k < 4 → (packed a n free).arg k = a.arg k) ∧
    (packed a n free).arg 4 = .word n ∧
    (packed a n free).info = free.info ∧ (packed a n free).out = free.out := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro k lt
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackBank
