module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLane

@[expose] public section
/-!
# Expose the two nested calls and their update-free result destinations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenChild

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

open HayateRustUllbcTargets (route resolved)

namespace DirectCall

def Called (method : Nat) (lib : Imports S) (cleanup : Dispose) (fuel depth j k : Nat) (mem : Heap)
    (s : S) (r : Next S) : Prop :=
  ∃ req after d final ans,
    depth = d+1 ∧ AtCall method j mem req after ∧
    HayateRustUllbcStack.Frame lib cleanup fuel d k s after req.values final ans r.state ∧
    r.receipt = some ⟨after,req,ans⟩ ∧
    (∀ v, ans = ⟨v,[]⟩ →
      r.heap = replace after (.localSlot (dst method j)) v)

def link (method j k l : Nat) :=
  match (raw method j).exit with
  | .call inv nxt _ => (inv.dest.direct == some (dst method j) && route method j inv.func == some k) &&
      nxt == l
  | _ => false

theorem child {method : Nat} (top : method < count) (ok : link method j k l = true)
    (hit : source method j = some (raw method j))
    (ran : block (handler lib cleanup fuel depth) cleanup method (raw method j) mem s = some r) :
    Called method lib cleanup fuel depth j k mem s r ∧ r.pc = some l := by
  have num := source_number hit
  rw [link] at ok
  obtain ⟨cur,out,body,called,exit⟩ := completed ran
  cases term : (raw method j).exit <;> rw [term] at ok called exit <;> try contradiction
  rename_i inv nxt err
  obtain ⟨reports₀,done⟩ := (Bool.and_eq_true _ _).mp ok
  have go : (some (some nxt,out) : Option (Option Nat × Heap)) = some (r.pc,r.heap) := exit
  obtain ⟨pc₀,out₀⟩ := Prod.mk.inj (Option.some.inj go)
  rw [call] at called
  have args : ∃ req after, prepare cur inv = some (req,after) := by
    rw [invoke] at called
    obtain ⟨⟨a,m⟩,used,_⟩ := Option.bind_eq_some_iff.mp called
    exact ⟨a,m,used⟩
  obtain ⟨a,m,used⟩ := args
  obtain ⟨slot,fn⟩ := (Bool.and_eq_true _ _).mp reports₀
  have target := (resolved method j used).trans (beq_iff_eq.mp fn)
  have dst : inv.dest.direct = some (dst method j) := beq_iff_eq.mp slot
  rw [← num] at target
  obtain ⟨d,last,changed,answer,ret⟩ := HayateRustUllbcStackReturn.performed
    top (source_mem hit) term used target called
  refine ⟨⟨a,m,d,last,answer,ret.lower,⟨cur,inv,nxt,err,body,term,used⟩,
    ret.frame,ret.record,?_⟩,pc₀.symm.trans (congrArg some (beq_iff_eq.mp done))⟩
  intro v val
  have changes := ret.updates
  rw [val] at changes
  cases changes
  rw [← out₀,HayateRustUllbcFixedResponses.local_write dst ret.assigned,val]

end DirectCall

abbrev Called (lib : Imports S) := DirectCall.Called method lib
abbrev link := DirectCall.link method

theorem child (ok : link j k l = true)
    (hit : source method j = some (raw method j))
    (ran : block (handler lib cleanup fuel depth) cleanup method (raw method j) mem s = some r) :
    Called lib cleanup fuel depth j k mem s r ∧ r.pc = some l := by
  exact DirectCall.child (by decide) ok hit ran

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenChild
