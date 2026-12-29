module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleEntry

@[expose] public section
/-!
# Recover depth checks and false exits of check_multi
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleDepth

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
/-- Successful evaluation keeps all five arguments live and excludes
    the oversized-depth exit. -/
theorem first (ctx : Context base l mem)
    (ran : block h cleanup method (raw 0) mem s = some r) :
    r.pc = some (if l.height > 32 then 1 else 2) ∧ Context base l r.heap := by
  let m := ((raw 0).body.foldlM step (edit mem l.params)).getD mem
  have body : (raw 0).body.foldlM step mem = some m := by
    conv => lhs; rw [← ctx.ready]
    rfl
  have bit : m (.localSlot 6) = .bits (decide (l.height > 32)).toNat := by
    change Datum.bits (HayateRustWordEval.apply (BitVec.ofNat 64 l.height)
      (BitVec.ofNat 64 32) .gt).toNat = _
    rw [HayateRustWordEval.apply,HayateRustWordEval.flag_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ctx.valid.height]
    rfl
  obtain ⟨go,eq,_⟩ := tested (d := 6) (x := 1) (y := 2) rfl body bit ran
  rw [eq]
  refine ⟨by simpa only [decide_eq_true_eq] using go,ctx.preserve _ ?_ rfl rfl rfl rfl rfl⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
theorem reject (ok : Accept h cleanup gas (some 3) mem s) : False := by
  obtain ⟨n,r,_,ran,tail⟩ := proceed ok
  cases ran
  have no := end_value tail
  change Datum.bits 0 = .bits 1 at no
  cases no

theorem too_deep (ok : Accept h cleanup gas (some 1) mem s) : False := by
  obtain ⟨n,r,_,ran,tail⟩ := proceed ok
  cases ran
  exact reject tail

theorem empty (ok : Accept h cleanup gas (some 6) mem s) : False := by
  obtain ⟨n,r,_,ran,tail⟩ := proceed ok
  cases ran
  exact reject tail

theorem mismatch (ok : Accept h cleanup gas (some 12) mem s) : False := by
  obtain ⟨n,r,_,ran,tail⟩ := proceed ok
  cases ran
  exact reject tail

theorem finished_early (ok : Accept h cleanup gas (some 29) mem s) : False := by
  obtain ⟨n,r,_,ran,tail⟩ := proceed ok
  cases ran
  have no := end_value tail
  change Datum.bits 0 = .bits 1 at no
  cases no
theorem checked_depth (ctx : Context base l mem) (ok : Accept h cleanup gas (some 0) mem s) :
    l.height ≤ 32 ∧ ∃ n after t, Context base l after ∧ Accept h cleanup n (some 2) after t := by
  obtain ⟨n,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,next⟩ := first ctx ran
  rw [go] at tail
  split at tail
  · exact (too_deep tail).elim
  exact ⟨by omega,n,r.heap,r.state,next,tail⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleDepth
