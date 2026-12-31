module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedCompare

@[expose] public section
/-!
# Borrowing the representative vector and the current commitment
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedReferences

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

open HayateRustUllbcVectors (borrowed)
open HayateRustUllbcUniformReads (copied)
open HayateRustUllbcRosterFrame (ownerId selected)

def sourceCopy : Backend → Step
  | .direct => .assign (.slot 41 54761) (.ref .shared (.deref (.slot 1 29200) 8699) (.copy (.metadata (.slot 1 29200) 827)))
  | .stacked => .assign (.slot 41 58924) (.ref .shared (.deref (.slot 1 58900) 39864) (.copy (.metadata (.slot 1 58900) 827)))

theorem borrow (st : Stored f x base) (fr : Searching x base mem n e)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 35 mem s r) :
    Advanced f x base n 35 r := by
  let mid := edit mem [(40,.vacant),(41,.vacant)]
  let src := Datum.pointer x.columns.target (some x.size)
  let after := edit (replace mid (.localSlot 41) src)
    [(42,.vacant),(43,.vacant),(44,.vacant),(45,.vacant),(45,ptr 4),(44,ptr 4),(44,.vacant)]
  have here : mid (.localSlot 1) = .pointer x.columns.target (some x.size) := fr.src
  have take : step mid (sourceCopy f) = some (replace mid (.localSlot 41) src) := by
    cases f <;> exact reborrow here
  have args : moves (method f) 35 mem = some (request (method f) 35 [ptr 4],after) := by
    have folded : (raw (method f) 35).body.foldlM step mem =
        (step mid (sourceCopy f) >>= ((raw (method f) 35).body.drop 3).foldlM step) := by
      cases f <;> rfl
    rw [moves,folded,take]
    cases f <;> rfl
  have len : (x.reps n).length < 2^64 := Nat.lt_of_succ_lt (pushable st fr.row)
  have row : (rootAt 4).load after = some (bits (x.reps n)) := by
    change (mem (.localSlot 4)).present = _
    rw [fr.seen]
    rfl
  have get : borrowed after (rootAt 4) = some ⟨view 4 (x.reps n).length,[]⟩ := by
    simp only [borrowed,items,row,bits,Option.bind_eq_bind,Option.bind_some,
      List.length_map,ite_eq_left len]
    rfl
  have eq : response codec p read s (method f) 35 after [ptr 4] =
      some (⟨view 4 (x.reps n).length,[]⟩,s) := by
    cases f <;> change (borrowed after (rootAt 4)).map _ = _ <;> rw [get] <;> rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran args eq
    (changed := after) rfl
  unfold Advanced
  rw [pos,heap]
  cases f <;> refine ⟨rfl,.call ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked,
    fr.iter,fr.row,fr.number,fr.elem,fr.active,fr.pass⟩ rfl rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

def rootRef : Backend → Place
  | .direct => .field (.deref (.slot 16 54760) 8213) (.adt 161 none) 1 54821
  | .stacked => .field (.deref (.slot 16 58922) 39854) (.adt 631 none) 1 54821

theorem read_ref (st : Stored f x base) (im : Mirror base mem)
    (addr : mem (.localSlot 16) = x.columns.ref n) (row : x.columns.rows[n]? = some e) :
    HayateRustUllbcHeap.read mem (rootRef f) = some (.pointer (address push e.root) none) := by
  have point := selected st.sources im row
  have ptr₀ : HayateRustUllbcHeap.address mem (rootRef f) =
      some (.field (x.columns.element n) (.adt (ownerId (kind f)) none) 1) := by
    rw [← overwrite addr]
    cases f <;> rfl
  rw [HayateRustUllbcHeap.read,ptr₀,Option.bind_eq_bind,Option.bind_some,Address.load,point]
  cases f <;> rfl

def rootValue := Place.field (.deref (.slot 78 31209) 4591) (.adt 74 none) 0 1221

theorem read_value (st : Stored f x base) (im : Mirror base mem)
    (addr : mem (.localSlot 78) = .pointer (address push e.root) none)
    (row : x.columns.rows[n]? = some e) :
    HayateRustUllbcHeap.read mem rootValue = some (digest (x.roots n)) := by
  have point := HayateRustUllbcUsedRoots.root st im row
  have ptr₀ : HayateRustUllbcHeap.address mem rootValue =
      some (.field (address push e.root) (.adt 74 none) 0) := by
    rw [← overwrite addr]
    rfl
  rw [HayateRustUllbcHeap.read,ptr₀,Option.bind_eq_bind,Option.bind_some,Address.load,point]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedReferences
