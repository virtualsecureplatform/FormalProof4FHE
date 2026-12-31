module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedReject

@[expose] public section
/-!
# Creating the empty representative vector and enumerated source cursor
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedInit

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

theorem initial (fr : Live x base mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 0 mem s r) :
    Advanced f x base 0 0 r := by
  cases f <;> cases ran <;>
    refine ⟨rfl,.empty ⟨?_,fr.src,fr.used,fr.vals⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem begin_iter (fr : Live x base mem)
    (vec : mem (.localSlot 4) = bits [])
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 2 mem s r) :
    Advanced f x base 0 2 r := by
  let m := edit mem [(5,.vacant),(5,.data 934 (some 0) []),(6,.vacant),
    (7,.vacant),(8,.vacant),(9,.vacant)]
  let sent := replace m (.localSlot 9) (.pointer x.columns.target (some x.size))
  have capture : m (.localSlot 1) = .pointer x.columns.target (some x.size) := fr.src
  have body : (raw (method f) 2).body.foldlM step mem = some sent := by
    cases f
    · change (step m (.assign (.slot 9 21593) (.ref .shared (.deref (.slot 1 29200) 8699)
        (.copy (.metadata (.slot 1 29200) 827)))) >>= some) = _
      rw [reborrow capture]
      rfl
    change (step m (.assign (.slot 9 58905) (.ref .shared (.deref (.slot 1 58900) 39864)
      (.copy (.metadata (.slot 1 58900) 827)))) >>= some) = _
    rw [reborrow capture]
    rfl
  rw [Ran,block,body] at ran
  cases f <;> cases ran <;>
    refine ⟨rfl,.slice ⟨⟨?_,fr.src,fr.used,fr.vals⟩,vec,rfl,fun i lt => (Nat.not_lt_zero i lt).elim⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem enumerate (fr : Carry x base mem 0)
    (val : mem (.localSlot 8) = x.columns.iterator 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 4 mem s r) :
    Advanced f x base 0 4 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;>
    refine ⟨rfl,.number ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem take_iter (fr : Carry x base mem 0)
    (val : mem (.localSlot 7) = x.columns.iterator 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 7 mem s r) :
    Advanced f x base 0 7 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;>
    refine ⟨rfl,.iter ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem loop (fr : Carry x base mem 0)
    (val : mem (.localSlot 6) = x.columns.iterator 0)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 8 mem s r) :
    Advanced f x base 0 8 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;>
    refine ⟨rfl,.loop ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,rfl,Nat.zero_le _⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedInit
