module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupFields

@[expose] public section
/-!
# Keep the validated group index when borrowing the worker inputs
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupFirst

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
def tested (mem : Heap) (l : Layout) (k : Nat) :=
  let head := ((firstBlock.body.take 21).foldlM step (edit mem (inputs l k))).getD mem
  let ptr := Datum.pointer l.shift.groups (some l.ng)
  edit head [(47,ptr),(10,ptr),(11,.bits l.ng),(12,.bits (flag k l.ng))]

theorem measuring (ctx : Context base l k mem) :
    firstBlock.body.foldlM step mem = some (tested mem l k) := by
  let head := ((firstBlock.body.take 21).foldlM step (edit mem (inputs l k))).getD mem
  have im : Mirror base head := by
    intro r
    refine Eq.trans ?_ (ctx.image r)
    cases r <;> rfl
  have eq : step head (copyField 47 85880 2 112057 false) =
      some (replace head (.localSlot 47) (.pointer l.shift.groups (some l.ng))) :=
    copy im ctx.loaded rfl rfl rfl
  have init : firstBlock.body.foldlM step mem =
      firstBlock.body.foldlM step (edit mem (inputs l k)) := by rw [ctx.install]
  rw [init]
  change (step head (copyField 47 85880 2 112057 false)).bind _ = _
  rw [eq]
  change (step (replace head (.localSlot 47) (.pointer l.shift.groups (some l.ng)))
      HayateRustUllbcGroupSlice.borrowSlice).bind _ = _
  rw [HayateRustUllbcGroupSlice.borrow_step]
  rfl

theorem measured (ctx : Context base l k mem)
    (ran : block h cleanup worker firstBlock mem s = some r) :
    r.pc = some 2 ∧ Context base l k r.heap ∧
      r.heap (.localSlot 9) = .bits k ∧ r.heap (.localSlot 11) = .bits l.ng ∧
      k % 2^64 < l.ng % 2^64 := by
  obtain ⟨cur,next,body,called,last⟩ := completed ran
  rw [measuring ctx] at body
  cases body
  have eq : next = tested mem l k := (Prod.mk.inj (Option.some.inj called)).1.symm
  subst next
  have e : firstBlock.exit = .check (.move (.slot 12 2098)) true
      (.bounds (.move (.slot 11 827)) (.copy (.slot 9 827))) 2 1 := rfl
  rw [e] at last
  obtain ⟨pc,read⟩ := asserted last
  have ok : flag k l.ng = 1 := Datum.bits.inj (read_slot (d := 12) rfl read)
  obtain ⟨_,_,_,got⟩ := HayateRustUllbcExit.bits read
  have dest : r.heap = replace (tested mem l k) (.localSlot 12) .vacant :=
    (Prod.mk.inj (Option.some.inj got)).2.symm
  rw [dest]
  refine ⟨pc,ctx.put _ ?_ rfl rfl rfl rfl rfl,rfl,rfl,flag_lt ok⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupFirst
