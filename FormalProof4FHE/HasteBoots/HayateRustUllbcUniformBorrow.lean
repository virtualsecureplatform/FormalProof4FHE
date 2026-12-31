module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformFields

@[expose] public section
/-!
# Restoring matrix context calls for the anchor and every iterator element
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformBorrow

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


open HayateRustUllbcUniformFrame
open HayateRustUllbcParameterServices (remaining takeOne)
variable {x : Test} {f : Side}
open HayateRustUllbcUniformState

open HayateRustUllbcUniformFields

theorem first_args (st : Stored f x base) (fr : LiveFrame x base mem)
    (called : AtCall (method f) 0 mem req after) :
    req.values = [x.ref 0] ∧ LiveFrame x base after := by
  obtain ⟨cur,inv,l,u,body,term,packed⟩ := called
  change (raw (method f) 0).body.foldlM step mem = some cur at body
  cases f
  · rw [body58_0 st fr] at body
    cases body
    cases term
    cases packed
    refine ⟨rfl,⟨?_,fr.arg⟩⟩
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  rw [body77_0 st fr] at body
  cases body
  cases term
  cases packed
  refine ⟨rfl,⟨?_,fr.arg⟩⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem item_args (fr : Active f x base mem n)
    (val : mem (.localSlot (f.pick 31 18)) = yielded f x n)
    (called : AtCall (method f) (f.pick 29 21) mem req after) :
    req.values = [x.ref (index f n)] ∧ Active f x base after n := by
  obtain ⟨cur,inv,l,u,body,term,packed⟩ := called
  change (raw (method f) (f.pick 29 21)).body.foldlM step mem = some cur at body
  rw [← overwrite val] at body
  cases f <;> cases body <;> cases term <;> cases packed <;>
    refine ⟨rfl,⟨⟨?_,fr.head⟩,fr.iter,fr.bound,fr.seen⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem anchor (st : Stored f x base) (fr : LiveFrame x base mem)
    (fixed : Child lib cleanup fuel f x base)
    (ran : block (handler lib cleanup fuel depth) cleanup (method f) (raw (method f) 0) mem s = some r) :
    Advanced f x base 0 0 r := by
  obtain ⟨⟨req,m,d,last,ans,_,call₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.DirectCall.child (k := child) (l := 2)
      (by cases f <;> decide) (by cases f <;> rfl) (by cases f <;> rfl) ran
  obtain ⟨args,mid⟩ := first_args st fr call₀
  have zero := fixed 0 (.inl rfl) mid.im (d := d) (args ▸ frame.executed)
  have same := Option.some.inj (frame.returned.symm.trans (HayateRustUllbcMatrixWrapper.exported zero))
  refine ⟨by cases f <;> exact pos,?_⟩
  rw [pos,write _ same]
  cases f <;> refine Phase.first ⟨?_,mid.arg⟩ rfl rfl
  all_goals
    intro q
    refine Eq.trans ?_ (mid.im q)
    cases q <;> rfl

theorem item (fr : Active f x base mem n)
    (val : mem (.localSlot (f.pick 31 18)) = yielded f x n)
    (fixed : Child lib cleanup fuel f x base)
    (ran : block (handler lib cleanup fuel depth) cleanup (method f)
      (raw (method f) (f.pick 29 21)) mem s = some r) :
    Advanced f x base n (f.pick 29 21) r := by
  obtain ⟨⟨req,m,d,last,ans,_,call₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.DirectCall.child (k := child) (l := f.pick 31 23)
      (by cases f <;> decide) (by cases f <;> rfl) (by cases f <;> rfl) ran
  obtain ⟨args,mid⟩ := item_args fr val call₀
  have member : index f n ∈ f.order := by
    rw [index,List.getElem?_eq_getElem fr.bound,Option.getD_some]
    exact List.getElem_mem _
  have zero := fixed (index f n) (.inr member) mid.im (d := d) (args ▸ frame.executed)
  have same := Option.some.inj (frame.returned.symm.trans (HayateRustUllbcMatrixWrapper.exported zero))
  refine ⟨by cases f <;> exact pos,?_⟩
  rw [pos,write _ same]
  cases f <;> refine Phase.received ⟨⟨?_,mid.head⟩,mid.iter,mid.bound,mid.seen⟩ rfl
  all_goals
    intro q
    refine Eq.trans ?_ (mid.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformBorrow
