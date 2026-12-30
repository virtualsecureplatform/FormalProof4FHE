module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerEvent

@[expose] public section
/-!
# Read the group slice in the relocated table-path frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableInput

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {n j i k d fuel depth : Nat}
    {mem after out : Heap} {s t : S} {req : Request} {inv : Invocation} {bb : BasicBlock}
    {p : Local} {orders : Order S} {env h : Handler S} {cleanup : Dispose}
    {a b : Address} {xs : List Datum} {r : Next S} {ev : Option Receipt}
/-- Use the actual four normal blocks from verify_table_paths. -/
def lengthBlock := tablePaths.ullbc.blocks[0]'(by decide +kernel)
def rangeBlock := tablePaths.ullbc.blocks[1]'(by decide +kernel)
def batchBlock := tablePaths.ullbc.blocks[2]'(by decide +kernel)
def endBlock := tablePaths.ullbc.blocks[3]'(by decide +kernel)

theorem entries :
    source tablePaths.id 0 = some lengthBlock ∧ source tablePaths.id 2 = some rangeBlock ∧
    source tablePaths.id 4 = some batchBlock ∧ source tablePaths.id 6 = some endBlock :=
  ⟨rfl,rfl,rfl,rfl⟩
def allocated (mem : Heap) :=
  [0,14,5,6,7,8].foldl (fun h d => replace h (.localSlot d) .vacant) mem

def field : Place :=
  .field (.deref (.slot 1 73996) 65129) (.adt 1108 none) 2 111223

/-- The caller's first reference points at a table whose third
    field is a slice with this length. -/
def Input (mem : Heap) (xs : List Datum) (n : Nat) :=
  ∃ a b : Address, xs[0]? = some (.pointer a none) ∧
    (Address.field a (.adt 1108 none) 2).load mem = some (.pointer b (some n))

def Loaded (mem : Heap) (n : Nat) :=
  ∃ b : Address, read (allocated mem) field = some (.pointer b (some n))

theorem unchanged (mem : Heap) (xs : List Datum) :
    allocated (enter tablePaths.id mem xs) = enter tablePaths.id mem xs := by
  have vac (m : Heap) (n : Nat) (empty : m (.localSlot n) = .vacant) :
      replace m (.localSlot n) .vacant = m := by
    funext r
    unfold replace
    split
    · subst r; exact empty.symm
    · rfl
  let m := enter tablePaths.id mem xs
  simp only [allocated,List.foldl_cons,List.foldl_nil]
  rw [vac m 0 rfl,vac m 14 rfl,vac m 5 rfl,vac m 6 rfl,vac m 7 rfl,vac m 8 rfl]
theorem loaded (arity : xs.length = (sourceBody tablePaths.id).arity)
    (ok : Input mem xs n) : Loaded (enter tablePaths.id mem xs) n := by
  obtain ⟨a,b,arg,get⟩ := ok
  refine ⟨address push b,?_⟩
  rw [unchanged]
  have ptr : enter tablePaths.id mem xs (.localSlot 1) =
      .pointer (address push a) none := argument arity arg
  have eq := (mirror tablePaths.id mem xs).load (.field a (.adt 1108 none) 2)
  rw [get] at eq
  simp only [HayateRustUllbcHeap.read,field,HayateRustUllbcHeap.address,Option.bind_eq_bind,Option.bind_some,
    Address.load,ptr,Datum.present,Datum.target]
  exact eq
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableInput
