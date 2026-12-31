module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyState

@[expose] public section
/-!
# Matrix context call, Result conversion and successful branch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyContext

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


open HayateRustUllbcKeyServices (columns shifted_columns)
open HayateRustUllbcKeyFrame
variable {x : Input} {f : Side}
open HayateRustUllbcKeyState

theorem first_args (fr : Live x base mem)
    (called : AtCall (method f) 0 mem req after) :
    req.values = [x.shifted] ∧ Live x base after := by
  obtain ⟨cur,inv,l,u,body,term,packed⟩ := called
  change (raw (method f) 0).body.foldlM step mem = some cur at body
  rw [← overwrite fr.param] at body
  cases f <;> cases body <;> cases term <;> cases packed <;>
    refine ⟨rfl,⟨?_,rfl,fr.key⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem anchor (fr : Live x base mem)
    (fixed : Child lib cleanup fuel x base)
    (ran : block (handler lib cleanup fuel depth) cleanup (method f) (raw (method f) 0) mem s = some r) :
    Advanced f x base 0 r := by
  obtain ⟨⟨req,m,d,last,ans,_,call₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.DirectCall.child (k := child) (l := 2)
      (by cases f <;> decide) (by cases f <;> rfl) (by cases f <;> rfl) ran
  obtain ⟨args,mid⟩ := first_args fr call₀
  have zero := fixed mid.im (d := d) (args ▸ frame.executed)
  have same := Option.some.inj (frame.returned.symm.trans (HayateRustUllbcMatrixWrapper.exported zero))
  refine ⟨pos,?_⟩
  rw [pos,write _ same]
  cases f <;> refine Phase.received ⟨?_,mid.param,mid.key⟩ rfl
  all_goals
    intro q
    refine Eq.trans ?_ (mid.im q)
    cases q <;> rfl

theorem map_anchor (fr : Live x base mem)
    (val : mem (.localSlot 8) = wrapped x.expected)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 2 mem s r) :
    Advanced f x base 2 r := by
  let m := replace mem (.localSlot 8) (wrapped x.expected)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 2) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.converted ⟨?_,fr.param,fr.key⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem try_anchor (fr : Live x base mem)
    (val : mem (.localSlot 7) = mapped f x.expected)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 4 mem s r) :
    Advanced f x base 4 r := by
  let m := replace mem (.localSlot 7) (mapped f x.expected)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 4) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.branch ⟨?_,fr.param,fr.key⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem test_anchor (fr : Live x base mem)
    (val : mem (.localSlot 6) = tested f x.expected)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 5 mem s r) :
    Advanced f x base 5 r := by
  let m := replace mem (.localSlot 6) (tested f x.expected)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 5) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.checked ⟨?_,fr.param,fr.key⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyContext
