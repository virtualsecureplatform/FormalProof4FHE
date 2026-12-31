module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLoads

@[expose] public section
/-!
# Read the extension-opening tag from the borrowed option
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenChoice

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
variable {x : Packet} {f : Nat → List Datum → Output}

open HayateRustUllbcOpenLoads (loaded)
open HayateRustUllbcGroupFields (edited)

def init (mem : Heap) := edit mem [(0,.vacant),(11,.vacant),(41,.vacant),(42,.vacant)]

theorem tag (ok : Stored x base) (fr : Initial x base mem) :
    HayateRustUllbcHeap.read (init mem) (.deref (.slot 7 73961) 4770) =
      some x.option := by
  have ptr₀ : init mem (.localSlot 7) = .pointer (address push x.submission) none := fr.sent
  have im : Mirror base (init mem) := edited fr.im _
  rw [HayateRustUllbcHeap.read,HayateRustUllbcHeap.address,HayateRustUllbcHeap.address]
  simp only [Option.bind_eq_bind,Option.bind_some,Address.load,ptr₀]
  exact loaded ok im

theorem choice (ok : Stored x base) (fr : Initial x base mem)
    (ran : block h cleanup method (raw method 0) mem s = some r) :
    Initial x base r.heap ∧ r.pc = some (if x.sent then 1 else 2) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  change (step (init mem) (.assign (.slot 11 2140) (.discriminant (.deref (.slot 7 73961) 4770)))
    >>= some) = some cur at body
  rw [step,HayateRustUllbcRvalue.assign,HayateRustUllbcRvalue.evaluate,tag ok fr,Packet.option] at body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  cases yes : x.sent <;> rw [yes] at body <;> cases body <;>
    obtain ⟨pc₀,mem₀⟩ := Prod.mk.inj (Option.some.inj go) <;>
    rw [← pc₀,← mem₀] <;>
    refine ⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,rfl⟩ <;>
    intro q <;> refine Eq.trans ?_ (fr.im q) <;> cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenChoice
