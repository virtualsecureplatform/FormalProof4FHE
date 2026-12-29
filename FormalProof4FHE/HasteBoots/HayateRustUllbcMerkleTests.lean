module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleCursor

@[expose] public section
/-!
# Recover the loop condition and the post-loop equality check
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleTests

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
theorem word_lt (small : x < 2^64) (short : y < 2^64) :
    (HayateRustWordEval.apply (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) .lt).toNat =
      (decide (x < y)).toNat := by
  rw [HayateRustWordEval.apply,HayateRustWordEval.flag_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt short]

theorem measure (c : Cursor base l k mem)
    (ran : block h cleanup method (raw 14) mem s = some r) :
    r.pc = some 16 ∧ Cursor base l k r.heap ∧ r.heap (.localSlot 19) = .bits k ∧
      r.heap (.localSlot 20) = .bits l.ids.length := by
  let before := saved mem l k
  let m := ((raw 14).body.take 5 |>.foldlM step before).getD mem
  have arg := reborrow (mem := m) (dst := 21) (dest := 56194) (ty := 30710)
    (inner := 30708) (word := 827) (src := 3)
    (show m (.localSlot 3) = .pointer (address push l.indices) (some l.ids.length) from rfl)
  have body : (raw 14).body.foldlM step mem =
      some (replace m (.localSlot 21) (.pointer (address push l.indices) (some l.ids.length))) := by
    rw [← c.installed]
    change (step m (.assign (.slot 21 56194) (.ref .shared (.deref (.slot 3 30710) 30708)
      (.copy (.metadata (.slot 3 30710) 827))))).bind _ = _
    rw [arg]
    rfl
  rw [block,body] at ran
  cases ran
  refine ⟨rfl,c.keep _ ?_ rfl rfl rfl rfl rfl rfl rfl,rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem continues (c : Cursor base l k mem)
    (first : mem (.localSlot 19) = .bits k)
    (second : mem (.localSlot 20) = .bits l.ids.length)
    (ran : block h cleanup method (raw 16) mem s = some r) :
    r.pc = some (if k < l.ids.length then 17 else 18) ∧ Cursor base l k r.heap := by
  let before := edit mem [(19,.bits k),(20,.bits l.ids.length)]
  let m := ((raw 16).body.foldlM step before).getD mem
  have e : before = mem := by
    simp only [before,edit,List.foldl_cons,List.foldl_nil]
    rw [overwrite first,overwrite second]
  have body : (raw 16).body.foldlM step mem = some m := by
    conv => lhs; rw [← e]
    rfl
  have bit : m (.localSlot 18) = .bits (decide (k < l.ids.length)).toNat := by
    rw [← word_lt c.word c.valid.count]
    rfl
  obtain ⟨go,eq,_⟩ := tested (d := 18) (x := 17) (y := 18) rfl body bit ran
  rw [eq]
  refine ⟨by simpa using go,c.keep _ ?_ c.root c.height c.ids c.leaves c.proof c.limit c.index⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem measure_exit (c : Cursor base l k mem)
    (ran : block h cleanup method (raw 21) mem s = some r) :
    r.pc = some 25 ∧ Cursor base l k r.heap ∧ r.heap (.localSlot 39) = .bits k ∧
      r.heap (.localSlot 40) = .bits l.ids.length := by
  let before := saved mem l k
  let m := ((raw 21).body.take 6 |>.foldlM step before).getD mem
  have arg := reborrow (mem := m) (dst := 41) (dest := 60708) (ty := 30710)
    (inner := 30708) (word := 827) (src := 3)
    (show m (.localSlot 3) = .pointer (address push l.indices) (some l.ids.length) from rfl)
  have body : (raw 21).body.foldlM step mem =
      some (replace m (.localSlot 41) (.pointer (address push l.indices) (some l.ids.length))) := by
    rw [← c.installed]
    change (step m (.assign (.slot 41 60708) (.ref .shared (.deref (.slot 3 30710) 30708)
      (.copy (.metadata (.slot 3 30710) 827))))).bind _ = _
    rw [arg]
    rfl
  rw [block,body] at ran
  cases ran
  refine ⟨rfl,c.keep _ ?_ rfl rfl rfl rfl rfl rfl rfl,rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem complete (c : Cursor base l k mem)
    (first : mem (.localSlot 39) = .bits k)
    (second : mem (.localSlot 40) = .bits l.ids.length)
    (ran : block h cleanup method (raw 25) mem s = some r) :
    r.pc = some (if k ≠ l.ids.length then 29 else 30) ∧ Cursor base l k r.heap := by
  let before := edit mem [(39,.bits k),(40,.bits l.ids.length)]
  let m := ((raw 25).body.foldlM step before).getD mem
  have e : before = mem := by
    simp only [before,edit,List.foldl_cons,List.foldl_nil]
    rw [overwrite first,overwrite second]
  have body : (raw 25).body.foldlM step mem = some m := by
    conv => lhs; rw [← e]
    rfl
  have bit : m (.localSlot 38) = .bits (k != l.ids.length).toNat := by
    rw [← word_ne c.word c.valid.count]
    rfl
  obtain ⟨go,eq,_⟩ := tested (d := 38) (x := 29) (y := 30) rfl body bit ran
  rw [eq]
  refine ⟨by simpa using go,c.keep _ ?_ c.root c.height c.ids c.leaves c.proof c.limit c.index⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleTests
