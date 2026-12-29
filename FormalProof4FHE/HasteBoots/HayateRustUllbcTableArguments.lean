module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableReady

@[expose] public section
/-!
# Fill the two parallel requests from evaluated registers with empty write lists
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableArguments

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
def callback : SiteRef := ⟨3,0,9⟩
def batch : SiteRef := ⟨1,0,8⟩

def child (a free : Call α) :=
  store (store free 0 (closure a).value) 1 (free.arg 1)

def outer (a free : Call α) :=
  store (store free 0 (groups a).value) 1 (closure a).value
theorem arguments (a free : Call α) :
    (child a free).arg 0 = .fields [a.arg 0,a.arg 1,a.arg 2,a.arg 3] ∧
    (child a free).arg 1 = free.arg 1 ∧
    (outer a free).arg 0 = .fields [.word 0,.word ((a.arg 0).get 2).len] ∧
    (outer a free).arg 1 = (child a free).arg 0 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem callback_read (m : Model α) (slot : b 9 = some (closure a)) :
    source m tablePaths.id a b callback = [closure a,.hole] := by
  change [(b 9).getD .hole,.hole] = _
  rw [slot]
  rfl

theorem batch_read (m : Model α) (slot : b 9 = some (closure a)) (range : b 5 = some (groups a)) :
    source m tablePaths.id a b batch = [groups a,closure a] := by
  change [(b 5).getD .hole,(b 9).getD .hole] = _
  rw [slot,range]
  rfl
theorem callback_ready (slot : b 9 = some (closure a)) :
    prepare pow m tablePaths.id a b callback free = some (child a free,[]) := by
  have no : ¬privateInput (target tablePaths.id callback) := by
    change ¬(tableCallback.id = variablePoint.id ∨ tableCallback.id = quadraticSteps.id)
    decide +kernel
  simp only [prepare,callback_read m slot,no,false_implies,ite_true]
  rfl

theorem batch_ready (slot : b 9 = some (closure a)) (range : b 5 = some (groups a)) :
    prepare pow m tablePaths.id a b batch free = some (outer a free,[]) := by
  have no : ¬privateInput (target tablePaths.id batch) := by exact fun h => h
  simp only [prepare,batch_read m slot range,no,false_implies,ite_true]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableArguments
