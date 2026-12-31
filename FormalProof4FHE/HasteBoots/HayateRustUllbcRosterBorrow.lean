module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterState

@[expose] public section
/-!
# Recover the borrowed parameter and its exact nested context call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterBorrow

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
set_option maxHeartbeats 3200000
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
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)

open HayateRustUllbcRosterFrame
variable {f : Kind} {x : Batch} {e : Entry}
open HayateRustUllbcRosterState

def borrowSource (x : Batch) (n : Nat) (mem : Heap) (f : Kind) :=
  edit mem ([(12,.vacant),(12,x.ref n),(13,.vacant),(14,.vacant),(14,ptr 2),(15,.vacant),
    (16,.vacant),(17,.vacant),(18,.vacant)] ++ if f = .manifest then [] else [(19,.vacant)])

def origin (f : Kind) : Place := match f with
  | .manifest => .deref (.slot 12 27974) 7957
  | .direct => .field (.deref (.slot 12 26693) 8213) (.adt 161 none) 0 7952
  | .stacked => .field (.deref (.slot 12 80630) 39854) (.adt 631 none) 0 75261

def loadRef (f : Kind) : Step := match f with
  | .manifest => .assign (.slot 24 7948) (.use (.copy (origin .manifest)) false)
  | .direct => .assign (.slot 26 7943) (.use (.copy (origin .direct)) false)
  | .stacked => .assign (.slot 26 68108) (.use (.copy (origin .stacked)) false)

def share (f : Kind) : Step := match f with
  | .manifest => .assign (.slot 18 7946) (.ref .shared (.deref (.slot 24 7948) 829) (.lit (.unit) 1353))
  | .direct => .assign (.slot 19 7941) (.ref .shared (.deref (.slot 26 7943) 829) (.lit (.unit) 1353))
  | .stacked => .assign (.slot 19 39837) (.ref .shared (.deref (.slot 26 68108) 39825) (.lit (.unit) 1353))

theorem read_param (st : Stored f x base) (im : Mirror base mem)
    (addr : mem (.localSlot 12) = x.ref n) (row : x.rows[n]? = some e) :
    HayateRustUllbcHeap.read mem (origin f) = some (.pointer (address push e.param) none) := by
  have point := selected st im row
  have ptr₀ : HayateRustUllbcHeap.address mem (origin f) =
      some (if f = .manifest then x.element n else .field (x.element n) (.adt (ownerId f) none) 0) := by
    rw [← overwrite addr]
    cases f <;> rfl
  rw [HayateRustUllbcHeap.read,ptr₀,Option.bind_eq_bind,Option.bind_some]
  cases f <;> first | exact point | (rw [ite_eq_right (by decide),Address.load,point]; rfl)

theorem sent (st : Stored f x base) (fr : Active f x base mem n e)
    (index : mem (.localSlot 8) = yielded f x n)
    (called : AtCall (method f) 12 mem req after) :
    req.values = [.pointer (address push e.param) none] ∧ Pending f x base after n e := by
  obtain ⟨cur,inv,l,u,body,term,packed⟩ := called
  let m := borrowSource x n (replace mem (.localSlot 8) (yielded f x n)) f
  have mid : Mirror base m := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases f <;> cases q <;> rfl
  have addr : m (.localSlot 12) = x.ref n := by cases f <;> rfl
  have last : (step m (loadRef f) >>= fun v => step v (share f) >>= some) = some cur := by
    rw [← overwrite index] at body
    cases f <;> exact body
  have data := read_param st mid addr fr.row
  cases f <;>
    rw [loadRef,step,HayateRustUllbcRvalue.assign,HayateRustUllbcRvalue.evaluate,
      HayateRustUllbcMove.take,HayateRustUllbcHeap.operand,data] at last <;>
    cases last <;> cases term <;> cases packed
  all_goals
    refine ⟨rfl,⟨⟨⟨?_⟩,fr.seen,fr.iter,fr.row⟩,rfl,rfl⟩⟩
    intro q
    refine Eq.trans ?_ (mid q)
    cases q <;> rfl

theorem child_reply (ret : post (.localSlot 0) = answerOf f z) :
    reply (child f) mem vs post = some ⟨answerOf f z,[]⟩ := by
  cases f
  · exact HayateRustUllbcMatrixWrapper.exported ret
  · exact HayateRustUllbcMatrixWrapper.exported ret
  exact HayateRustUllbcStackedExecution.exported ret

theorem receive (st : Stored f x base) (fr : Active f x base mem n e)
    (index : mem (.localSlot 8) = yielded f x n)
    (fixed : Children lib cleanup fuel f x base)
    (ran : block (handler lib cleanup fuel depth) cleanup (method f) (raw (method f) 12) mem s = some r) :
    Advanced f x base n 12 r := by
  obtain ⟨⟨req,m,d,last,ans,_,call₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.DirectCall.child (k := child f) (l := 14)
      (by cases f <;> decide) (by cases f <;> rfl) (by cases f <;> rfl) ran
  obtain ⟨args,mid⟩ := sent st fr index call₀
  have zero := fixed fr.row mid.im (d := d) (args ▸ frame.executed)
  have same := Option.some.inj (frame.returned.symm.trans (child_reply (f := f) zero))
  refine ⟨pos,?_⟩
  rw [pos,write _ same]
  cases f <;> refine Phase.received ⟨⟨⟨?_⟩,mid.seen,mid.iter,mid.row⟩,mid.pointer,mid.dst⟩ rfl
  all_goals
    intro q
    refine Eq.trans ?_ (mid.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterBorrow
