module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleBreaks

@[expose] public section
/-!
# Derive the two checked offsets for adjacent index comparisons
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleBounds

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
theorem guarded {reason : HayateRustUllbc.Panic}
    (term : bb.exit = .check (.move (.slot d 2098)) true reason j u)
    (body : bb.body.foldlM step mem = some after)
    (ran : block h cleanup method bb mem s = some r) :
    r.pc = some j ∧ r.heap = replace after (.localSlot d) .vacant := by
  obtain ⟨cur,out,done,called,last⟩ := completed ran
  rw [body] at done
  cases done
  rw [term] at called last
  have eq : after = out := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨go,read⟩ := HayateRustUllbcExit.asserted last
  obtain ⟨v,_,_,took⟩ := HayateRustUllbcExit.bits read
  rw [take] at took
  obtain ⟨_,_,moved⟩ := Option.bind_eq_some_iff.mp took
  exact ⟨go,(Prod.mk.inj (Option.some.inj moved)).2.symm⟩

theorem decrease (positive : k > 0) (small : k < 2^64) :
    (BitVec.ofNat 64 k - BitVec.ofNat 64 1).toNat = k-1 := by
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (show 1 < 2^64 by decide),
    show 2^64 - 1 + k = 2^64 + (k-1) by omega,Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]
theorem current (c : Cursor base l k mem)
    (ran : block h cleanup method (raw 17) mem s = some r) :
    r.pc = some 20 ∧ Cursor base l k r.heap ∧ r.heap (.localSlot 23) = .bits k := by
  let m := ((raw 17).body.foldlM step (saved mem l k)).getD mem
  have body : (raw 17).body.foldlM step mem = some m := by
    conv => lhs; rw [← c.installed]
    rfl
  obtain ⟨go,eq⟩ := guarded (j := 20) (u := 19) (d := 25)
    (reason := .bounds (.move (.slot 28 827)) (.copy (.slot 27 827))) rfl body ran
  rw [eq]
  refine ⟨go,c.keep _ ?_ rfl rfl rfl rfl rfl rfl rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem previous (c : Cursor base l k mem) (positive : k > 0)
    (got : mem (.localSlot 22) = .bits x)
    (ran : block h cleanup method (raw 27) mem s = some r) :
    r.pc = some 32 ∧ Cursor base l k r.heap ∧ r.heap (.localSlot 33) = .bits (k-1) ∧
      r.heap (.localSlot 22) = .bits x := by
  let m := ((raw 27).body.foldlM step (saved mem l k)).getD mem
  have body : (raw 27).body.foldlM step mem = some m := by
    conv => lhs; rw [← c.installed]
    rfl
  obtain ⟨go,eq⟩ := guarded (j := 32) (u := 31) (d := 36)
    (reason := .bounds (.move (.slot 40 827)) (.copy (.slot 38 827))) rfl body ran
  rw [eq]
  refine ⟨go,c.keep _ ?_ rfl rfl rfl rfl rfl rfl rfl,?_,got⟩
  · intro root
    refine Eq.trans ?_ (c.image root)
    cases root <;> rfl
  rw [← decrease positive c.word]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleBounds
