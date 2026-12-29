module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafBorrow

@[expose] public section
/-!
# Recover the digest vector from arbitrary successful runs of table_hashes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafReturns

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
theorem advance (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (hit : source method j = some bb) (before : Holds read (some j) mem)
    (valid : later method (some j) mem)
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r) :
    Holds read r.pc r.heap := by
  obtain ⟨active,alias,child,returned⟩ := transition hit ran
  have location := source_number hit
  constructor
  · intro h
    rcases active h with rfl|⟨old,rfl|same⟩
    · exact ⟨[],empty ran,by decide +kernel,by simp [each]⟩
    · have j₀ : j = 41 := location.symm
      subst j
      obtain ⟨ds,acc,_,seen⟩ := before.active old
      obtain ⟨msg,digest₀⟩ := before.child rfl
      obtain ⟨eq,len⟩ := appended ran acc (before.alias rfl) digest₀
      refine ⟨_,eq,?_,?_⟩
      · simpa only [List.length_append,List.length_singleton] using len
      intro z member
      rcases List.mem_append.mp member with hd|last
      · exact seen z hd
      exact ⟨msg,List.mem_singleton.mp last⟩
    rw [stable safe quiet hit same ran]
    exact before.active old
  · intro h
    rcases alias h with rfl|⟨old,same⟩
    · exact reserved safe ran
    rw [stable safe quiet hit same ran]
    exact before.alias old
  · intro h
    cases child h
    exact computed safe ran
  intro h
  rcases returned h with rfl|impossible|⟨old,same⟩
  · have j₀ : j = 26 := location.symm
    subst j
    obtain ⟨ds,acc,len,seen⟩ := before.active rfl
    rw [finished safe ran,acc]
    exact ⟨ds,rfl,len,seen⟩
  · rw [later,impossible] at valid
    exact False.elim valid
  rw [stable safe quiet hit same ran]
  exact before.returned old
theorem method_run (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (before : Holds read pc mem)
    (ran : run (handlerFor eval p orders read env cleanup fuel depth)
      cleanup method gas pc mem s = some (post,t))
    (good : Good method none post) : OutputSlot read (post (.localSlot 0)) := by
  induction gas generalizing pc mem s with
  | zero =>
    cases pc <;> cases ran
    exact before.returned rfl
  | succ gas ih =>
    cases pc with
    | none => cases ran; exact before.returned rfl
    | some j =>
      have valid := continuation (fuel := fuel) (depth := depth)
        (f := (helpers eval p).payload)
        (lib := restrict (producing (helpers eval p))
          (scheduled orders (HayateRustUllbcDigestSites.separate (service read) env)))
        safe top ran good
      obtain ⟨_,_,hit,done,tail⟩ := HayateRustUllbcDriver.split ran
      exact ih (advance safe quiet hit before valid done) tail
theorem rebased (f : Root → Root) (ds : List Output) :
    value f (result ds) = result ds := by
  simp only [result,vector,value,map_eq,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,relocated]

theorem exported (ret : post (.localSlot 0) = result ds) :
    reply method mem xs post = some ⟨result ds,[]⟩ := by
  apply HayateRustUllbcPathResult.exported (.inr (.inl rfl))
  rw [ret,rebased]
  rfl

theorem returned (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (frame : Frame (library (helpers eval p) orders read env) cleanup fuel depth method
      s mem xs post a t)
    (ok : HayateRustUllbcExit.success a.value = true) :
    ∃ ds, post (.localSlot 0) = result ds ∧ a = ⟨result ds,[]⟩ ∧
      ds.length < 2^64 ∧ each read ds := by
  have good := (HayateRustUllbcStackReturn.good_iff frame).mpr (fun _ => ok)
  obtain ⟨ds,ret,len,seen⟩ := method_run safe quiet (initial read _) frame.executed good
  exact ⟨ds,ret,Option.some.inj (frame.returned.symm.trans (exported ret)),len,seen⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafReturns
