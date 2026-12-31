module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenView

@[expose] public section
/-!
# Recover the full Merkle call from the submitted extension opening
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenPath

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
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → Output}

open HayateRustUllbcOpenView (ReadyPath)
open HayateRustUllbcPathData (Valid)
open HayateRustUllbcOpenLoads (path_data)

theorem sent (ok : Stored x base) (fr : ReadyPath x base mem ds)
    (len : ds.length = x.ids.length)
    (called : AtCall method 31 mem req after) :
    req.values = (x.tree ds).layout.args ∧ Frame x base after ∧ Valid (x.tree ds) after := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := called
  let first₀ := Step.assign (.slot 55 73972) (.ref .shared (.deref (.slot 56 73973) 48112)
    (.copy (.metadata (.slot 56 73973) 827)))
  let tail := [Step.dead 57,.live 59,.live 60,
    .assign (.slot 60 73979) (.ref .shared
      (.field (.deref (.slot 10 73963) 4769) (.adt 96 none) 1 4740) (.lit (.unit) 1353)),
    .assign (.slot 59 73978) (.ref .shared (.deref (.slot 60 73979) 4740) (.lit (.unit) 1353))]
  change (step mem first₀ >>= tail.foldlM step) = some cur at ran
  rw [← overwrite fr.borrows] at ran
  have label : (replace mem (.localSlot 10) (.pointer x.opened none)) (.localSlot 56) =
      .pointer (rootAt 18) (some ds.length) := fr.view
  rw [show step (replace mem (.localSlot 10) (.pointer x.opened none)) first₀ =
    some (replace (replace mem (.localSlot 10) (.pointer x.opened none))
      (.localSlot 55) (view 18 ds.length)) from reborrow label] at ran
  cases ran
  cases e
  rw [← overwrite fr.expected,← overwrite fr.depth,← overwrite fr.keys] at packed
  cases packed
  refine ⟨rfl,⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,rfl⟩,path_data ok ?_ fr.some₀ fr.leaves len⟩ <;>
    intro q <;> refine Eq.trans ?_ (fr.im q) <;> cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenPath
