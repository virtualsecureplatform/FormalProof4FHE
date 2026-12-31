module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedReferences

@[expose] public section
/-!
# Executing the search on the borrowed references and the actual index vector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedSearch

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

open HayateRustUllbcUsedReferences (rootRef rootValue read_ref read_value)
open HayateRustUllbcUniformReads (copied)
open HayateRustUllbcGroupFields (edited)

def build (x : Data) (n : Nat) (e : Entry) (mem : Heap) :=
  edit mem [(42,view 4 (x.reps n).length),(44,.vacant),(46,.vacant),
    (78,.pointer (address push e.root) none),(46,digest (x.roots n))]

theorem built (st : Stored f x base) (fr : Searching x base mem n e)
    (val : mem (.localSlot 43) = view 4 (x.reps n).length) :
    (raw (method f) 39).body.foldlM step mem = some (build x n e mem) := by
  let m := edit mem [(42,view 4 (x.reps n).length),(44,.vacant),(46,.vacant)]
  let q := replace m (.localSlot 78) (.pointer (address push e.root) none)
  have im : Mirror base m := edited fr.im _
  have im₁ : Mirror base q := HayateRustUllbcRootLoads.preserve im _ _
  have a := reborrow (src := 43) (ty := 54659) (inner := 30708) (dst := 42)
    (dest := 41924) (word := 827) val
  have r₁ := copied (dst := 78) (ty := 31209) (c := false) (read_ref st im fr.elem fr.row)
    (by cases f <;> rfl)
  have r₂ := copied (dst := 46) (ty := 1221) (c := true)
    (read_value st im₁ rfl fr.row) rfl
  have list : (raw (method f) 39).body =
      [.assign (.slot 42 41924) (.ref .shared (.deref (.slot 43 54659) 30708) (.copy (.metadata (.slot 43 54659) 827))),
       .dead 44,.live 46,.assign (.slot 78 31209) (.use (.copy (rootRef f)) false),
       .assign (.slot 46 1221) (.use (.copy rootValue) true)] := by
    cases f <;> rfl
  rw [list,List.foldlM_cons,a,Option.bind_eq_bind,Option.bind_some]
  change (step m (.assign (.slot 78 31209) (.use (.copy (rootRef f)) false)) >>=
      fun v => step v (.assign (.slot 46 1221) (.use (.copy rootValue) true)) >>= some) = _
  rw [r₁,Option.bind_eq_bind,Option.bind_some]
  change (step q (.assign (.slot 46 1221) (.use (.copy rootValue) true)) >>= some) = _
  rw [r₂]
  rfl

theorem call (st : Stored f x base) (fr : Searching x base mem n e)
    (val : mem (.localSlot 43) = view 4 (x.reps n).length)
    (ptr₀ : mem (.localSlot 41) = .pointer x.columns.target (some x.size))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 39 mem s r) :
    Advanced f x base n 39 r := by
  let src := Datum.pointer x.columns.target (some x.size)
  let after := edit (build x n e (replace mem (.localSlot 41) src))
    [(41,.vacant),(42,.vacant),(46,.vacant)]
  let vs := [src,view 4 (x.reps n).length,digest (x.roots n)]
  have args : moves (method f) 39 mem = some (request (method f) 39 vs,after) := by
    rw [moves,built st fr val]
    conv => lhs; rw [← overwrite ptr₀]
    cases f <;> rfl
  have im : Mirror base after := edited (edited (HayateRustUllbcRootLoads.preserve fr.im _ _) _) _
  have load : (rootAt 4).load after = some (bits (x.reps n)) := by
    change (mem (.localSlot 4)).present = _
    rw [fr.seen]
    rfl
  have get := HayateRustUllbcUsedRoots.search st im (Nat.le_of_lt (bound fr.row)) load
  have eq : response codec p read s (method f) 39 after vs =
      some (⟨pick (x.previous n),[]⟩,s) := by
    cases f <;> change (HayateRustUllbcUsedServices.representative after vs).map _ = _ <;>
      unfold vs src view <;> rw [get] <;> rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran args eq
    (changed := after) rfl
  unfold Advanced
  rw [pos,heap]
  cases f <;> refine ⟨rfl,.decide ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked,
    fr.iter,fr.row,fr.number,fr.elem,fr.active,fr.pass⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedSearch
