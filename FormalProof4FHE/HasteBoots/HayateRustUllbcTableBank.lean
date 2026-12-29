module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableState

@[expose] public section
/-!
# Read the exact range and four captured arguments from the projected Rust locals
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableBank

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {m : Model α} {a : Call α} {b : Bank α} {bb : BasicBlock}
    {i k n : Nat} {op : Instruction} {e : Term} {prev : Value α} {pc : Option Nat}
    {h : Handler S} {cleanup : Dispose} {mem : Heap} {s : S} {r : Next S}
/-- Evaluate the local equations from the actual argument bank.
    Before the batch no assignment refers to an earlier result. -/
def prefixBank (m : Model α) (a : Call α) (bb : BasicBlock) (b : Bank α) : Nat → Bank α
  | 0 => b
  | k+1 =>
    let old := prefixBank m a bb b k
    match (instructions tablePaths.id bb)[k]? with
    | some op => assign m a op (tablePaths.registers.write bb.number k) old (.fields [])
    | none => old
def origin (m : Model α) (a : Call α) (number : Nat) : Bank α :=
  let start := initial tablePaths.registers a
  let middle := prefixBank m a lengthBlock start (instructions tablePaths.id lengthBlock).length
  let ready := prefixBank m a rangeBlock middle (instructions tablePaths.id rangeBlock).length
  match number with
  | 0 => start
  | 2 => middle
  | _ => ready

def atOp (m : Model α) (a : Call α) (bb : BasicBlock) (k : Nat) : Bank α :=
  prefixBank m a bb (origin m a bb.number) k

def closure (a : Call α) : Cell α :=
  .prepend (.plain (a.arg 0)) (.prepend (.plain (a.arg 1))
    (.pair (.plain (a.arg 2)) (.plain (a.arg 3))))

def groups (a : Call α) : Cell α :=
  .pair (.plain (.word 0)) (.plain (.word ((a.arg 0).get 2).len))
theorem stored (m : Model α) (a : Call α) :
    atOp m a batchBlock 10 9 = some (closure a) ∧
    atOp m a batchBlock 10 5 = some (groups a) := by
  exact ⟨rfl,rfl⟩
def independent : Term → Bool
  | .ret _ => false
  | .field _ e | .less e _ | .unary _ e => independent e
  | .binary _ e f => independent e && independent f
  | _ => true

theorem same_read (ok : independent e = true) :
    compute m a b prev e = compute m a b (.fields []) e := by
  induction e <;> simp_all only [independent,Bool.and_eq_true,Bool.false_eq_true,compute]

theorem same_write (ok : independent e = true) :
    calculate m a b prev e = calculate m a b (.fields []) e := by
  simp only [calculate,same_read ok]

def valid (bb : BasicBlock) := (List.range (instructions tablePaths.id bb).length).all fun k =>
  (tablePaths.registers.write bb.number k).all independent

theorem verified : (sourceBody tablePaths.id).blocks.all valid = true := by decide +kernel
theorem next_bank (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (pos : (instructions tablePaths.id bb)[k]? = some op) :
    assign m a op ((registers tablePaths.id).write bb.number k) (atOp m a bb k) prev =
      atOp m a bb (k+1) := by
  have lt := List.getElem?_eq_some_iff.mp pos
  have ok := List.all_eq_true.mp (List.all_eq_true.mp verified bb hit) k
    (List.mem_range.mpr lt.choose)
  have eq : registers tablePaths.id = tablePaths.registers := rfl
  rw [eq]
  conv => rhs; rw [atOp,prefixBank,pos]
  unfold atOp assign
  cases step : tablePaths.registers.write bb.number k with
  | none => rfl
  | some e =>
    rw [step] at ok
    simp only [Option.bind_some,same_write (show independent e = true from ok)]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableBank
