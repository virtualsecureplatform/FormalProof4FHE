module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkChild
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkStart

@[expose] public section
/-!
# Exact arguments of the forwarded single block
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkSingle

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
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
open HayateRustUllbcRootLoads (preserve less less_eq)
open HayateRustUllbcBulkServices
open HayateRustUllbcFixedServices (fixed)
open HayateRustUllbcStatic (image)
open TranscriptFrame (littleEndian)
variable {cb : Nat}
open HayateRustUllbcBulkFrame (Scalar gold Row Group method serializeWords Stored Frame Loop)
variable {x : Group} {row : Row}
open HayateRustUllbcBulkLoads (load_context load_callback load_rows load_row load_vals)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcMove (take)
open HayateRustUllbcRvalue (assign evaluate)

structure Pick (x : Group) (base mem : Heap) : Prop extends Frame x base mem where
  context : mem (.localSlot 7) = .pointer (address push x.context) none
  index : mem (.localSlot 8) = .bits x.idx
  offset : mem (.localSlot 10) = .bits 0

theorem select (fr : Frame x base mem)
    (ran : block h cleanup method (raw method 3) mem s = some r) :
    Pick x base r.heap ∧ r.pc = some 6 := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [← overwrite fr.ctx,← overwrite fr.idx,← overwrite fr.blocks] at body
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 3).exit = .check (.move (.slot 12 2098)) true
      (.bounds (.move (.slot 13 827)) (.copy (.slot 12 827))) 6 5 := rfl
  rw [term] at go
  obtain ⟨pos,got⟩ := asserted go
  rw [pop_flag got]
  refine ⟨⟨⟨?_,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,pos⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

def src := Place.index (.deref (.slot 3 82536) 111770) (.copy 10 827) 111771
def copy := Step.assign (.slot 83 29578) (.use (.copy src) false)

theorem selected (ok : Stored x cb base) (fr : Pick x base mem) (ix : x.rows[0]? = some row) :
    step mem copy = some (replace mem (.localSlot 83) row.borrow) := by
  have ptr : HayateRustUllbcHeap.address mem (.deref (.slot 3 82536) 111770) =
      some (.slice x.addr x.rows.length) := by
    change (mem (.localSlot 3)).present.bind Datum.target = _
    rw [fr.blocks]
    rfl
  have pos : HayateRustUllbcHeap.position mem (.copy 10 827) = some 0 := by
    rw [HayateRustUllbcHeap.position,fr.offset]
    rfl
  have addr : HayateRustUllbcHeap.address mem src = some (x.element 0) := by
    rw [src,HayateRustUllbcHeap.address,ptr]
    simp only [Option.bind_eq_bind,Option.bind_some,pos]
    rfl
  have rd : HayateRustUllbcHeap.read mem src = some row.borrow := by
    rw [HayateRustUllbcHeap.read,addr]
    exact load_row ok fr.im ix
  rw [copy,step,assign,evaluate,take,operand,rd]
  rfl

def values (x : Group) (row : Row) :=
  [Datum.pointer (address push x.context) none,.bits 0,.bits x.idx,row.borrow]

theorem sent (ok : Stored x cb base) (fr : Pick x base mem) (ix : x.rows[0]? = some row)
    (called : AtCall method 6 mem req after) :
    req.values = values x row ∧ Mirror base after := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := called
  change (step mem copy >>= fun m => step m (.assign (.slot 9 19183)
    (.ref .shared (.deref (.slot 83 29578) 2201) (.copy (.metadata (.slot 83 29578) 827)))) >>= some) =
    some cur at ran
  rw [selected ok fr ix] at ran
  have label : replace mem (.localSlot 83) row.borrow (.localSlot 83) =
      .pointer (address push row.start) (some row.vals.length) := rfl
  simp only [Option.bind_eq_bind,Option.bind_some,reborrow label] at ran
  cases ran
  cases e
  rw [← overwrite fr.context,← overwrite fr.index] at packed
  cases packed
  refine ⟨rfl,?_⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkSingle
