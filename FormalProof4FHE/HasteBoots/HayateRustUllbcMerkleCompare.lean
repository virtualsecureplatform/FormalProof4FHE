module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleRead

@[expose] public section
/-!
# Compare the current index to the depth bound and to its predecessor
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleCompare

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports handler)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcSliceServices (install)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcMove (take)
open HayateRustUllbcStore (replace)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields (edit edited)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcMerkleEntry
open HayateRustUllbcMerkleDepth (reject empty mismatch finished_early checked_depth)
open HayateRustUllbcMerkleEmpty (service checked_nonempty)
open HayateRustUllbcMerkleLengths (word_ne checked_length)
open HayateRustUllbcMerkleCursor
open HayateRustUllbcMerkleTests
open HayateRustUllbcMerkleBreaks
open HayateRustUllbcMerkleBounds
open HayateRustUllbcMerkleRead
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {base mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {eval : Eval} {req : Request} {cur : Heap}
    {x y z : Nat} {v : Datum} {addr : Address}
variable {l : Layout}
theorem range_check (c : Cursor base l k mem)
    (lt : k < l.ids.length) (pos : mem (.localSlot 23) = .bits (k))
    (ran : block h cleanup method (raw 20) mem s = some r) :
    r.pc = some (if l.ids[k] ≥ 2^l.height then 22 else 23) ∧
      Cursor base l k r.heap ∧ r.heap (.localSlot 22) = .bits l.ids[k] := by
  let before := saved mem l k
  have e : before = mem := by exact c.installed
  have ctx : Context base l before := by rw [e]; exact c.toContext
  have idx : before (.localSlot 23) = .bits (k) := by rw [e]; exact pos
  have ok : k < l.ids.length := by omega
  let v := l.ids[k]
  let m := (((raw 20).body.drop 1).foldlM step (replace before (.localSlot 22) (.bits v))).getD mem
  have body : (raw 20).body.foldlM step mem = some m := by
    conv => lhs; rw [← e]
    change (step before (.assign (.slot 22 827) (.use (.copy (atIndex 23)) true))).bind _ = _
    rw [copied ctx idx ok]
    rfl
  have small : v < 2^64 := c.valid.words v (List.getElem_mem ok)
  have bit : m (.localSlot 26) = .bits (decide (v ≥ 2^l.height)).toNat := by
    rw [← word_ge small c.cap]
    rfl
  obtain ⟨go,eq,_⟩ := tested (d := 26) (x := 22) (y := 23) rfl body bit ran
  rw [eq]
  refine ⟨by simpa only [decide_eq_true_eq] using go,
    c.keep _ ?_ rfl rfl rfl rfl rfl rfl rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem order_check (c : Cursor base l k mem)
    (lt : k < l.ids.length) (seen : mem (.localSlot 22) = .bits l.ids[k])
    (pos : mem (.localSlot 33) = .bits (k-1))
    (ran : block h cleanup method (raw 32) mem s = some r) :
    r.pc = some (if l.ids[k-1]'(by omega) ≥ l.ids[k] then 36 else 37) ∧
      Cursor base l k r.heap := by
  let before := replace (saved mem l k) (.localSlot 22) (.bits l.ids[k])
  have e : before = mem := by unfold before; rw [c.installed,overwrite seen]
  have ctx : Context base l before := by rw [e]; exact c.toContext
  have idx : before (.localSlot 33) = .bits (k-1) := by rw [e]; exact pos
  have ok : k-1 < l.ids.length := by omega
  let v := l.ids[k-1]
  let m := (((raw 32).body.drop 1).foldlM step (replace before (.localSlot 32) (.bits v))).getD mem
  have body : (raw 32).body.foldlM step mem = some m := by
    conv => lhs; rw [← e]
    change (step before (.assign (.slot 32 827) (.use (.copy (atIndex 33)) true))).bind _ = _
    rw [copied ctx idx ok]
    rfl
  have small : v < 2^64 := c.valid.words v (List.getElem_mem ok)
  have short : l.ids[k] < 2^64 := c.valid.words _ (List.getElem_mem lt)
  have bit : m (.localSlot 31) = .bits (decide (v ≥ l.ids[k])).toNat := by
    rw [← word_ge small short]
    rfl
  obtain ⟨go,eq,_⟩ := tested (d := 31) (x := 36) (y := 37) rfl body bit ran
  rw [eq]
  refine ⟨by simpa only [decide_eq_true_eq] using go,
    c.keep _ ?_ rfl rfl rfl rfl rfl rfl rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem has_previous (c : Cursor base l k mem) (seen : mem (.localSlot 22) = .bits x)
    (ran : block h cleanup method (raw 23) mem s = some r) :
    r.pc = some (if k > 0 then 27 else 28) ∧ Cursor base l k r.heap ∧
      r.heap (.localSlot 22) = .bits x := by
  let m := ((raw 23).body.foldlM step (saved mem l k)).getD mem
  have body : (raw 23).body.foldlM step mem = some m := by
    conv => lhs; rw [← c.installed]
    rfl
  have bit : m (.localSlot 29) = .bits (decide (k > 0)).toNat := by
    change Datum.bits (HayateRustWordEval.apply (BitVec.ofNat 64 k) (BitVec.ofNat 64 0) .gt).toNat = _
    rw [HayateRustWordEval.apply,HayateRustWordEval.flag_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt c.word]
    rfl
  obtain ⟨go,eq,_⟩ := tested (d := 29) (x := 27) (y := 28) rfl body bit ran
  rw [eq]
  refine ⟨by simpa only [decide_eq_true_eq] using go,
    c.keep _ ?_ rfl rfl rfl rfl rfl rfl rfl,seen⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleCompare
