module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenChild

@[expose] public section
/-!
# Associate each digest call with its exact block, index, round and context
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLeaf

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

open HayateRustUllbcOpenLane (ReadyLeaf)

def Hashes (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Packet) (base : Heap)
    (f : Nat → Output) : Prop :=
  ∀ ⦃n idx row after d s final ans t⦄, x.sent = true → x.ids[n]? = some idx →
    x.rows[n]? = some row → Mirror base after →
    HayateRustUllbcStack.Frame lib cleanup fuel d 148 s after (x.leafArgs n idx row)
      final ans t → final (.localSlot 0) = digest (f n)

theorem sent (fr : ReadyLeaf x base mem n ds idx row)
    (called : AtCall method 32 mem req after) :
    req.values = x.leafArgs n idx row ∧ Cursor x base after n ds ∧
      after (.localSlot 35) = ptr 18 := by
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := called
  change (step mem (.assign (.slot 43 69041) (.ref .shared (.deref (.slot 44 73968) 22987)
    (.copy (.metadata (.slot 44 73968) 827)))) >>= fun m => step m (.dead 45) >>= some) =
    some cur at ran
  rw [reborrow fr.data] at ran
  cases ran
  cases e
  rw [← overwrite fr.context,← overwrite fr.phase,← overwrite fr.key] at packed
  cases packed
  refine ⟨rfl,⟨⟨⟨?_,fr.ctx,fr.round,fr.root,fr.height,fr.width,fr.ids,fr.sent⟩,fr.some₀,fr.borrows⟩,fr.index,fr.leaves⟩,fr.dest⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

structure Hashed (x : Packet) (base mem : Heap) (n : Nat) (ds : List Output)
    (dg : Output) : Prop extends Cursor x base mem n ds where
  dest : mem (.localSlot 35) = ptr 18
  answer : mem (.localSlot 36) = digest dg

theorem hashed (cert : Hashes lib cleanup fuel x base f)
    (fr : ReadyLeaf x base mem n ds idx row)
    (key : x.ids[n]? = some idx) (hit : x.rows[n]? = some row)
    (ran : block (handler lib cleanup fuel depth) cleanup method (raw method 32) mem s = some r) :
    Hashed x base r.heap n ds (f n) ∧ r.pc = some 35 := by
  obtain ⟨⟨req,after,d,final,ans,_,at₀,frame,_,write⟩,pos⟩ :=
    HayateRustUllbcOpenChild.child (k := 148) (l := 35) (by decide +kernel) rfl ran
  obtain ⟨vals,next₀,dest⟩ := sent fr at₀
  rw [vals] at frame
  have slot := cert fr.some₀ key hit next₀.im frame
  have reply : ans = ⟨digest (f n),[]⟩ := Option.some.inj
    (frame.returned.symm.trans (HayateRustUllbcDigestReturns.exported (by decide +kernel) slot))
  rw [write _ reply]
  refine ⟨⟨⟨⟨⟨?_,next₀.ctx,next₀.round,next₀.root,next₀.height,next₀.width,next₀.ids,next₀.sent⟩,next₀.some₀,next₀.borrows⟩,next₀.index,next₀.leaves⟩,dest,rfl⟩,pos⟩
  intro q
  refine Eq.trans ?_ (next₀.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLeaf
