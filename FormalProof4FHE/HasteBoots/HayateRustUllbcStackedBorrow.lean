module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedFrame

@[expose] public section
/-!
# Recover the matrix parameter and the exact result of its recursive call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedBorrow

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
open HayateRustUllbcStackedFrame
variable {x : Input}

def member (k ty : Nat) :=
  Place.field (.deref (.slot 1 51072) 39825) (.adt 627 none) k ty

theorem read_param (st : Stored x base) (alive : Live x base mem) (k ty : Nat) :
    HayateRustUllbcHeap.read mem (member k ty) =
      ([Datum.pointer (address push x.param) none,.bits x.vars,.bits x.width][k]?).bind
        Datum.present := by
  have ptr₀ : HayateRustUllbcHeap.address mem (member k ty) =
      some (.field (address push x.holder) (.adt 627 none) k) := by
    rw [← overwrite alive.arg]
    rfl
  rw [HayateRustUllbcHeap.read,ptr₀,Option.bind_eq_bind,Option.bind_some,Address.load,
    load st alive]
  rfl

theorem sent (st : Stored x base) (alive : Live x base mem)
    (called : AtCall method 0 mem req after) :
    req.values = [.pointer (address push x.param) none] ∧ Live x base after := by
  obtain ⟨cur,inv,l,u,body,e,packed⟩ := called
  let m := edit mem [(0,.vacant),(7,.vacant),(40,.vacant),(41,.vacant),(42,.vacant),
    (43,.vacant),(2,.vacant),(3,.vacant),(4,.vacant),(5,.vacant),(6,.vacant)]
  have mid : Live x base m := ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.arg⟩
  change (step m (.assign (.slot 40 7954) (.use (.copy (member 0 7955)) false)) >>= fun a =>
    step a (.assign (.slot 6 18733) (.ref .shared (.deref (.slot 40 7954) 829)
      (.lit (.unit) 1353))) >>= some) = some cur at body
  rw [step,HayateRustUllbcRvalue.assign,HayateRustUllbcRvalue.evaluate,HayateRustUllbcMove.take,
    HayateRustUllbcHeap.operand,read_param st mid] at body
  cases body
  cases e
  cases packed
  refine ⟨rfl,?_,mid.arg⟩
  intro q
  refine Eq.trans ?_ (mid.im q)
  cases q <;> rfl

theorem receive (st : Stored x base) (alive : Live x base mem)
    (fixed : Child lib cleanup fuel base x z)
    (ran : block (handler lib cleanup fuel depth) cleanup method (raw method 0) mem s = some r) :
    Advanced x base z read 0 r := by
  obtain ⟨⟨req,m,d,last,ans,_,call₀,fr,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.DirectCall.child (k := matrixContext.id) (l := 2) (by decide) rfl rfl ran
  obtain ⟨args,mid⟩ := sent st alive call₀
  have zero := fixed mid.im (d := d) (args ▸ fr.executed)
  have same := Option.some.inj
    (fr.returned.symm.trans (HayateRustUllbcMatrixWrapper.exported zero))
  refine ⟨pos,?_,trivial⟩
  rw [pos,write _ same]
  refine Phase.received ⟨?_,mid.arg⟩ rfl
  intro q
  refine Eq.trans ?_ (mid.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedBorrow
