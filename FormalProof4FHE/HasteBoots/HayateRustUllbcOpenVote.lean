module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenPath
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathResult

@[expose] public section
/-!
# Recover a true Merkle execution from the accepted extension vote
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenVote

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

open HayateRustUllbcPathData (Valid)
open HayateRustUllbcOpenView (ReadyPath)

def Authenticated (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Packet)
    (ds : List Output) : Prop :=
  ∃ depth s after final t, Valid (x.tree ds) after ∧
    HayateRustUllbcStack.Frame lib cleanup fuel depth 137 s after (x.tree ds).layout.args
      final ⟨.bits 1,[]⟩ t

theorem checked_path (ok : Stored x base) (fr : ReadyPath x base mem ds)
    (len : ds.length = x.ids.length)
    (ran : block (handler lib cleanup fuel depth) cleanup method (raw method 31) mem s = some r) :
    Frame x base r.heap ∧ r.pc = some 34 ∧
      (r.heap (.localSlot 51) = .bits 1 → Authenticated lib cleanup fuel x ds) := by
  obtain ⟨⟨req,after,d,final,ans,_,at₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.child (k := 137) (l := 34) (by decide +kernel) rfl ran
  obtain ⟨vals,next₀,data⟩ := HayateRustUllbcOpenPath.sent ok fr len at₀
  have quiet := HayateRustUllbcPathResult.returned (.inl rfl) frame.returned
  rw [vals] at frame
  rcases ans with ⟨v,changes⟩
  cases quiet
  rw [write v rfl]
  refine ⟨⟨⟨?_,next₀.ctx,next₀.round,next₀.root,next₀.height,next₀.width,next₀.ids,next₀.sent⟩,next₀.some₀,next₀.borrows⟩,pos,?_⟩
  · intro q
    refine Eq.trans ?_ (next₀.im q)
    cases q <;> rfl
  intro yes
  change v = .bits 1 at yes
  subst v
  exact ⟨d,s,after,final,r.state,data,frame⟩

theorem vote (fr : Frame x base mem)
    (ran : block h cleanup method (raw method 34) mem s = some r) :
    (r.pc = some 36 ∧ mem (.localSlot 51) = .bits 1 ∧ Frame x base r.heap) ∨
      (r.pc = some 37 ∧ mem (.localSlot 51) = .bits 0) := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  cases body
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [show (raw method 34).exit = .bool (.move (.slot 51 2098)) 36 37 from rfl] at go
  rcases branch go with ⟨got,pos⟩|⟨got,pos⟩
  · exact .inr ⟨pos,HayateRustUllbcBranchReads.read_slot rfl got⟩
  rw [HayateRustUllbcForwardFrames.pop_flag got]
  refine .inl ⟨pos,HayateRustUllbcBranchReads.read_slot rfl got,⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenVote
