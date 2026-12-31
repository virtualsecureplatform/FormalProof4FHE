module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedBounds

@[expose] public section
/-!
# Respect the used-source mask and advance past skipped or completed rows
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedMask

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

open HayateRustUllbcUniformReads (copied)

def usedSlot : Place :=
  .index (.deref (.slot 2 54736) 45986) (.copy 18 827) 2098

theorem mask (st : Stored f x base) (fr : Focus x base mem n e)
    (val : mem (.localSlot 18) = .bits n) (hit : x.used[n]? = some use) :
    (raw (method f) 15).body.foldlM step mem = some (replace mem (.localSlot 17) (bit use)) := by
  have addr : HayateRustUllbcHeap.address mem usedSlot =
      some (.element (.slice x.mptr x.used.length) n) := by
    rw [← overwrite val,← overwrite fr.used]
    rfl
  have read : HayateRustUllbcHeap.read mem usedSlot = some (bit use) := by
    rw [HayateRustUllbcHeap.read,addr,Option.bind_eq_bind,Option.bind_some,
      Address.load,HayateRustUllbcUsedLoads.mask st fr.im]
    simp only [Option.bind_eq_bind,Option.bind_some,Datum.elements,List.getElem?_map,hit,
      Option.map_some]
    rfl
  have body := copied (dst := 17) (ty := 2098) (c := true) read rfl
  have eq : (raw (method f) 15).body = [.assign (.slot 17 2098) (.use (.copy usedSlot) true)] :=
    by cases f <;> rfl
  rw [eq,List.foldlM_cons,body]
  rfl

theorem branch (st : Stored f x base) (fr : Focus x base mem n e)
    (val : mem (.localSlot 18) = .bits n) (lt : n < x.used.length)
    (ran : block h cleanup (method f) (raw (method f) 15) mem s = some r) :
    Advanced f x base n 15 r := by
  have hit := List.getElem?_eq_getElem lt
  rw [block,mask st fr val hit] at ran
  cases b : x.used[n] with
  | false =>
    rw [b] at hit ran
    have hs := HayateRustUllbcUsedProperties.skip fr.row hit
    have ok : Checked x n := ⟨e,false,fr.row,hit,by intro h; contradiction⟩
    have seen : mem (.localSlot 4) = bits (x.reps (n+1)) := by rw [hs.2,fr.seen]
    have prev : mem (.localSlot 5) = baseValue (x.anchor (n+1)) := by rw [hs.1,fr.prev]
    have no : x.used[n]? ≠ some true := by simp [hit]
    cases f <;> cases ran <;> refine ⟨(ite_eq_right no).symm,
      .unused ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,seen,prev,extend fr.checked ok⟩,fr.iter,bound fr.row⟩ ok⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  | true =>
    rw [b] at hit ran
    cases f <;> cases ran <;> refine ⟨(ite_eq_left hit).symm,
      .item ⟨⟨⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,
        fr.iter,fr.row⟩,fr.number,fr.elem⟩,hit⟩⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl

theorem unused (fr : Loop x base mem (n+1))
    (ran : block h cleanup (method f) (raw (method f) 19) mem s = some r) :
    Advanced f x base n 19 r := by
  cases f <;> cases ran <;>
    refine ⟨rfl,.loop ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,fr.iter,fr.le⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem pushed (fr : Loop x base mem (n+1))
    (ok : Checked x n)
    (ran : block h cleanup (method f) (raw (method f) 45) mem s = some r) :
    Advanced f x base n 45 r := by
  cases f <;> cases ran <;>
    refine ⟨rfl,.back ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,fr.iter,fr.le⟩ ok⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem same (fr : Loop x base mem (n+1))
    (ok : Checked x n)
    (ran : block h cleanup (method f) (raw (method f) 51) mem s = some r) :
    Advanced f x base n 51 r := by
  cases f <;> cases ran <;>
    refine ⟨rfl,.back ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,fr.iter,fr.le⟩ ok⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem back (fr : Loop x base mem (n+1))
    (ran : block h cleanup (method f) (raw (method f) 47) mem s = some r) :
    Advanced f x base n 47 r := by
  cases f <;> cases ran <;>
    refine ⟨rfl,.loop ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,fr.iter,fr.le⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedMask
