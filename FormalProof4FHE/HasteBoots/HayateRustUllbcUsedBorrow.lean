module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedMask

@[expose] public section
/-!
# Passing the selected source to the matrix or stacked context operation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedBorrow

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
variable {idx : Nat} {expected dg : Output}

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


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

open HayateRustUllbcUsedModel
variable {f : Backend} {x : Data} {e : Entry} {use : Bool} {js : List Nat}
    {as₀ bs : List Nat} {prior : Output}

open HayateRustUllbcUsedFrame
open HayateRustUllbcUsedProperties (lookup_valid checked_valid skip more fresh found)
open HayateRustUllbcUsedServices (scan nextRow)
local notation "pick" => HayateRustUllbcUsedServices.index
variable {m : Nat}

open HayateRustUllbcUsedState
open HayateRustUllbcUsedReject (Accept)

open HayateRustUllbcRosterFrame (selected ownerId)

def parameter : Backend → Place
  | .direct => .field (.deref (.slot 16 54760) 8213) (.adt 161 none) 0 18285
  | .stacked => .field (.deref (.slot 16 58922) 39854) (.adt 631 none) 0 110413

def share : Backend → Step
  | .direct => .assign (.slot 25 7939) (.ref .shared (.deref (.slot 77 18765) 829) (.lit (.unit) 1353))
  | .stacked => .assign (.slot 25 39835) (.ref .shared (.deref (.slot 77 58925) 39825) (.lit (.unit) 1353))

def loadRef (f : Backend) : Step :=
  .assign (.slot 77 (if f = .direct then 18765 else 58925)) (.use (.copy (parameter f)) false)

theorem read_param (st : Stored f x base) (im : Mirror base mem)
    (addr : mem (.localSlot 16) = x.columns.ref n) (row : x.columns.rows[n]? = some e) :
    HayateRustUllbcHeap.read mem (parameter f) = some (.pointer (address push e.param) none) := by
  have point := selected st.sources im row
  have ptr₀ : HayateRustUllbcHeap.address mem (parameter f) =
      some (.field (x.columns.element n) (.adt (ownerId (kind f)) none) 0) := by
    rw [← overwrite addr]
    cases f <;> rfl
  rw [HayateRustUllbcHeap.read,ptr₀,Option.bind_eq_bind,Option.bind_some,Address.load,point]
  cases f <;> rfl

theorem sent (st : Stored f x base) (fr : Chosen x base mem n e)
    (called : AtCall (method f) 18 mem req after) :
    req.values = [.pointer (address push e.param) none] ∧ Chosen x base after n e := by
  obtain ⟨cur,inv,l,u,body,term,packed₀⟩ := called
  let m := edit mem [(18,.vacant),(17,.vacant),(21,.vacant),(22,.vacant),
    (23,.vacant),(24,.vacant),(25,.vacant)]
  have mid : Mirror base m := HayateRustUllbcGroupFields.edited fr.im _
  have addr : m (.localSlot 16) = x.columns.ref n := fr.elem
  have last : (step m (loadRef f) >>= fun v => step v (share f) >>= some) = some cur := by
    cases f <;> exact body
  have data := read_param st mid addr fr.row
  rw [loadRef,step,HayateRustUllbcRvalue.assign,HayateRustUllbcRvalue.evaluate,
    HayateRustUllbcMove.take,HayateRustUllbcHeap.operand,data] at last
  cases f <;> cases last <;> cases term <;> cases packed₀
  all_goals
    refine ⟨rfl,⟨⟨⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,
      fr.iter,fr.row⟩,fr.number,fr.elem⟩,fr.active⟩⟩
    intro q
    refine Eq.trans ?_ (mid q)
    cases q <;> rfl

theorem receive (st : Stored f x base) (fr : Chosen x base mem n e)
    (fixed : Children lib cleanup fuel f x base)
    (ran : block (handler lib cleanup fuel depth) cleanup (method f) (raw (method f) 18) mem s = some r) :
    Advanced f x base n 18 r := by
  obtain ⟨⟨req,m,d,last,ans,_,call₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.DirectCall.child (k := child f) (l := 21)
      (by cases f <;> decide) (by cases f <;> rfl) (by cases f <;> rfl) ran
  obtain ⟨args,mid⟩ := sent st fr call₀
  have zero := fixed fr.row fr.active mid.im (d := d) (args ▸ frame.executed)
  have same := Option.some.inj
    (frame.returned.symm.trans (HayateRustUllbcRosterBorrow.child_reply (f := kind f) zero))
  refine ⟨pos,?_⟩
  rw [pos,write _ same]
  cases f <;> refine Phase.received ⟨⟨⟨⟨⟨?_,mid.src,mid.used,mid.vals⟩,mid.seen,mid.prev,
    mid.checked⟩,mid.iter,mid.row⟩,mid.number,mid.elem⟩,mid.active⟩ rfl
  all_goals
    intro q
    refine Eq.trans ?_ (mid.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedBorrow
