module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCounter

@[expose] public section
/-!
# One SHAKE digest per query for successful Rust table_hashes executions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafLength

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
open HayateRustUllbcLeafSlots
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcLeafBorrow (empty appended computed finished reserved)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcRelocate (value push pop map_eq back)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcWriteback (reply reply_iff)
open HayateRustUllbcLocalLibrary (restrict)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcGroupSlice (flag flag_lt)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcLeafBorrow (entered pushCall)
open HayateRustUllbcLeafCount
open HayateRustUllbcHeap (operand)
open HayateRustUllbcRvalue (binary)
open HayateRustUllbcLeafCounter (measured tested incremented)
open HayateRustUllbcMirror (enter)
open HayateRustUllbcRelocate (address)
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
theorem cursor (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (hit : source method j = some bb) (before : Counting read addr n (some j) mem)
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r) :
    Cursor n r.pc r.heap := by
  have location := source_number hit
  rcases (edge hit ran).2 with idle|rfl|rfl|rfl|rfl|rfl|rfl|⟨tag,same,v,index⟩
  · unfold Cursor
    rw [idle]
    exact True.intro
  · exact initialized n ran
  · have eq : j = 17 := location.symm
    subst j
    exact zero safe quiet before.count ran
  · have eq : j = 20 := location.symm
    subst j
    exact measured before ran
  · have eq : j = 23 := location.symm
    subst j
    exact tested before.count ran
  · have eq : j = 41 := location.symm
    subst j
    exact pushed before ran
  · have eq : j = 42 := location.symm
    subst j
    exact incremented before.count ran
  exact same_cursor before.count tag same (stable safe quiet hit v ran)
    (stable safe quiet hit index ran)

theorem advance (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (hit : source method j = some bb) (before : Counting read addr n (some j) mem)
    (valid : later method (some j) mem)
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r) :
    Counting read addr n r.pc r.heap := by
  refine ⟨HayateRustUllbcLeafReturns.advance safe quiet hit before.slots valid ran,
    argument safe quiet hit before ran, cursor safe quiet hit before ran, ?_⟩
  intro h
  have location := source_number hit
  rcases (transition hit ran).2.2.2 h with rfl|impossible|⟨old,same⟩
  · have j₀ : j = 26 := location.symm
    subst j
    obtain ⟨ds,acc,_,seen⟩ := before.slots.active rfl
    rw [finished safe ran,acc]
    refine ⟨ds,rfl,?_,seen⟩
    rw [← size_eq acc]
    exact before.count
  · rw [later,impossible] at valid
    exact False.elim valid
  rw [stable safe quiet hit same ran]
  exact before.output old
theorem method_run (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (before : Counting read addr n pc mem)
    (ran : run (handlerFor eval p orders read env cleanup fuel depth)
      cleanup method gas pc mem s = some (post,t))
    (good : Good method none post) : ∃ ds, post (.localSlot 0) = result ds ∧
      ds.length = n % 2^64 ∧ each read ds := by
  induction gas generalizing pc mem s with
  | zero =>
    cases pc <;> cases ran
    exact before.output rfl
  | succ gas ih =>
    cases pc with
    | none => cases ran; exact before.output rfl
    | some j =>
      have valid := continuation (fuel := fuel) (depth := depth)
        (f := (helpers eval p).payload)
        (lib := restrict (producing (helpers eval p))
          (scheduled orders (HayateRustUllbcDigestSites.separate (service read) env)))
        safe top ran good
      obtain ⟨_,_,hit,done,tail⟩ := HayateRustUllbcDriver.split ran
      exact ih (advance safe quiet hit before valid done) tail
theorem started (read : Read) (mem : Heap)
    (arity : xs.length = (sourceBody method).arity)
    (src : xs[4]? = some (.pointer addr (some n))) :
    Counting read (address push addr) n (some 0) (enter method mem xs) := by
  refine ⟨initial read _,fun _ => ?_,True.intro,?_⟩
  · exact HayateRustUllbcMirror.argument arity src
  intro eq
  contradiction

theorem returned (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (frame : Frame (library (helpers eval p) orders read env) cleanup fuel depth method
      s mem xs post a t)
    (ok : HayateRustUllbcExit.success a.value = true)
    (src : xs[4]? = some (.pointer addr (some n))) :
    ∃ ds, post (.localSlot 0) = result ds ∧ a = ⟨result ds,[]⟩ ∧
      ds.length = n % 2^64 ∧ each read ds := by
  have good := (HayateRustUllbcStackReturn.good_iff frame).mpr (fun _ => ok)
  obtain ⟨ds,ret,len,seen⟩ := method_run safe quiet (started read _ frame.arity src)
    frame.executed good
  exact ⟨ds,ret,Option.some.inj (frame.returned.symm.trans
    (HayateRustUllbcLeafReturns.exported ret)),len,seen⟩

theorem exact_length (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (frame : Frame (library (helpers eval p) orders read env) cleanup fuel depth method
      s mem xs post a t)
    (ok : HayateRustUllbcExit.success a.value = true)
    (src : xs[4]? = some (.pointer addr (some n))) (bound : n < 2^64) :
    ∃ ds, post (.localSlot 0) = result ds ∧ a = ⟨result ds,[]⟩ ∧
      ds.length = n ∧ each read ds := by
  rw [← Nat.mod_eq_of_lt bound] -- the input is a machine-sized slice
  exact returned safe quiet frame ok src
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafLength
