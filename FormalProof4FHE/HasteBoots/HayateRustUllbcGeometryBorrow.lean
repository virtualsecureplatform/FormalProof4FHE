module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryCompare

@[expose] public section
/-!
# Check the context of each borrowed matrix and resume the setup iterator
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryBorrow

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


open HayateRustUllbcGeometryServices (dimensions dims validWidth defined short variablesFor
  ownedArray successDims badWidth enumerated someItem noItem pair)
open HayateRustUllbcGeometryFrame
variable {x : Input}
open HayateRustUllbcGeometryState

theorem sent (fr : Point x base mem n)
    (called : AtCall method 42 mem req after) :
    req.values = [x.ref n] ∧ Active x base after n := by
  obtain ⟨cur,inv,l,u,body,term,packed⟩ := called
  rw [← overwrite fr.pointer] at body
  cases body
  cases term
  cases packed
  refine ⟨rfl,⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem receive (fr : Point x base mem n) (valid : Checked x n)
    (fixed : Child lib cleanup fuel x base)
    (ran : block (handler lib cleanup fuel depth) cleanup method (raw method 42) mem s = some r) :
    Advanced x base n 42 r := by
  obtain ⟨⟨req,m,d,last,ans,_,call₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.DirectCall.child (k := child) (l := 44) (by decide) rfl rfl ran
  obtain ⟨args,mid⟩ := sent fr call₀
  have zero := fixed (i := n) fr.bound mid.im (d := d) (args ▸ frame.executed)
  have same := Option.some.inj (frame.returned.symm.trans (HayateRustUllbcMatrixWrapper.exported zero))
  refine ⟨pos,?_⟩
  rw [pos,write _ same]
  refine Phase.received ⟨⟨?_,mid.width,mid.regular,mid.seen⟩,mid.iter,mid.bound⟩ rfl valid
  intro q
  refine Eq.trans ?_ (mid.im q)
  cases q <;> rfl

theorem check44 (fr : Active x base mem n)
    (val : mem (.localSlot 57) = wrapped (x.rows n).result) (valid : Checked x n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 44 mem s r) :
    Advanced x base n 44 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.converted ⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩ rfl valid⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem check46 (fr : Active x base mem n)
    (val : mem (.localSlot 56) = mapped (x.rows n).result) (valid : Checked x n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 46 mem s r) :
    Advanced x base n 46 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.flow ⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩ rfl valid⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem check47 (fr : Active x base mem n)
    (val : mem (.localSlot 55) = branched (x.rows n).result) (valid : Checked x n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 47 mem s r) :
    Advanced x base n 47 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.checked ⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩ rfl valid⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem extend (fr : Active x base mem n)
    (val : mem (.localSlot 55) = branched (x.rows n).result) (valid : Checked x n)
    (ran : block h cleanup method (raw method 48) mem s = some r) :
    Advanced x base n 48 r := by
  have seen : ∀ i, i < n+1 → Checked x i := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact fr.seen i lt
    exact valid
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.back ⟨⟨?_,fr.width,fr.regular,seen⟩,fr.iter,fr.bound⟩ valid⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem back (fr : Loop x base mem (n+1))
    (ran : block h cleanup method (raw method 50) mem s = some r) :
    Advanced x base n 50 r := by
  cases ran
  refine ⟨rfl,.loop ⟨⟨?_,fr.width,fr.regular,fr.seen⟩,fr.iter,fr.bound⟩⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryBorrow
