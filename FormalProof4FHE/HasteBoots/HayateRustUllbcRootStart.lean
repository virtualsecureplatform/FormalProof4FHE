module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootLoads

@[expose] public section
/-!
# Initialize the result vector and unsigned commitment cursor
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootStart

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {tree expected dg : Output}
open HayateRustUllbcRootFrame (method commitment Batch element acc result Stored Frame Cursor Active)
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
variable {x : Batch}
open HayateRustUllbcRootLoads (load_root load_tree load_index load_count load_context preserve less lower upper)

def pre (mem : Heap) :=
  (([0,18,19,26,27,30,31,36,37,40,41,44,45,8,9,10].map Step.live).foldlM step mem).getD mem
def borrow (d dst : Nat) :=
  Step.assign (.slot d dst) (.ref .shared (.deref (.slot 3 73138) 48475)
    (.copy (.metadata (.slot 3 73138) 827)))

theorem length_at_start (fr : Frame x base mem)
    (ran : block h cleanup method (raw method 0) mem s = some r) :
    Frame x base r.heap ∧ r.pc = some 2 ∧ r.heap (.localSlot 9) = .bits x.cs.length := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  change (step (pre mem) (borrow 10 73140) >>= some) = some cur at body
  have label : pre mem (.localSlot 3) = .pointer (address push x.commitments) (some x.cs.length) :=
    fr.cs
  rw [borrow,reborrow label] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← pc₀,← mem₀]
  refine ⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem capacity (ok : Stored x base) (fr : Frame x base mem) (len₀ : mem (.localSlot 9) = .bits x.cs.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 2 mem s r) :
    Frame x base r.heap ∧ r.pc = some 4 ∧ r.heap (.localSlot 8) = .vector [] := by
  let m := afterMoves method 2 (replace mem (.localSlot 9) (.bits x.cs.length))
  have moved : moves method 2 mem = some (request method 2 [.bits x.cs.length],m) := by
    conv => lhs; rw [← overwrite len₀]
    rfl
  have got : response codec p read s method 2 m [.bits x.cs.length] =
      some (⟨.vector [],[]⟩,s) := by
    change (HayateRustUllbcVectors.eval m .withCapacity [.bits x.cs.length]).map _ = _
    rw [HayateRustUllbcVectors.eval,ite_eq_left ok.fits]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  rw [heap,pos]
  refine ⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,rfl,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem start (fr : Frame x base mem) (empty : mem (.localSlot 8) = .vector [])
    (ran : block h cleanup method (raw method 4) mem s = some r) :
    Cursor x base r.heap 0 ∧ r.pc = some 5 := by
  cases ran
  refine ⟨⟨⟨?_,fr.flag,fr.ctx,fr.cs,fr.ts,fr.ix,fr.sz⟩,empty,rfl,Nat.zero_le _⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootStart
