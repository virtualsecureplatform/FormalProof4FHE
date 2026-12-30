module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableBank

@[expose] public section
/-!
# Track the exact register bank until the parallel request
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableReady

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {m : Model α} {a : Call α} {b : Bank α} {bb : BasicBlock}
    {i k n : Nat} {op : Instruction} {e : Term} {prev : Value α} {pc : Option Nat}
    {h : Handler S} {cleanup : Dispose} {mem : Heap} {s : S} {r : Next S}
variable {job ref : SiteRef} {how : Poll} {d : Nat}
def Entry (m : Model α) (a : Call α) (pc : Option Nat) (b : Bank α) :=
  ∀ n, pc = some n → n ≤ 4 → b = origin m a n

def Current (m : Model α) (a : Call α) (bb : BasicBlock) (k : Nat) (b : Bank α) :=
  bb.number ≤ 4 → b = atOp m a bb k

theorem first (m : Model α) (a : Call α) :
    Entry m a (some 0) (initial (registers tablePaths.id) a) := by
  rintro _ eq _
  cases eq
  rfl

theorem start (entry : Entry m a (some bb.number) b) : Current m a bb 0 b :=
  fun small => entry _ rfl small
theorem advance (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (pos : (instructions tablePaths.id bb)[k]? = some op)
    (before : Current m a bb k b) :
    Current m a bb (k+1) (assign m a op ((registers tablePaths.id).write bb.number k) b prev) := by
  intro small
  rw [before small]
  exact next_bank hit pos

theorem transfer (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (last : Current m a bb (instructions tablePaths.id bb).length b)
    (ran : block h cleanup tablePaths.id bb mem s = some r) :
    Entry m a r.pc b := by
  intro n pc small
  have limit := early hit ran pc small
  rw [last limit]
  obtain ⟨_,_,_,_,exit⟩ := completed ran
  rcases cases_table hit with rfl|rfl|rfl|rfl
  · have next : r.pc = some 2 := (Prod.mk.inj (Option.some.inj exit)).1.symm
    cases pc.symm.trans next
    rfl
  · have next : r.pc = some 4 := (Prod.mk.inj (Option.some.inj exit)).1.symm
    cases pc.symm.trans next
    rfl
  · have next : r.pc = some 6 := (Prod.mk.inj (Option.some.inj exit)).1.symm
    cases pc.symm.trans next
    omega
  · change 6 ≤ 4 at limit
    omega
def worker : Instruction → Bool
  | .invoke _ _ _ (some _) => true
  | _ => false

def jobs := (List.range (instructions tablePaths.id batchBlock).length).filter fun k =>
  ((instructions tablePaths.id batchBlock)[k]?).any worker

theorem positions : jobs = [10] := by decide +kernel

theorem prepared (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (site : siteHooks tablePaths.id bb.number = .worker ref job)
    (pos : (instructions tablePaths.id bb)[k]? = some (.invoke ref d how (some job)))
    (before : Current m a bb k b) :
    b 9 = some (closure a) ∧ b 5 = some (groups a) := by
  obtain rfl := at_batch hit site
  have atJob : k ∈ jobs := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose,?_⟩
    rw [pos]
    rfl
  rw [positions,List.mem_singleton] at atJob
  rw [before (by decide +kernel),atJob]
  exact stored m a
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableReady
