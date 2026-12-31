module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootMoves

@[expose] public section
/-!
# Recover both internal calls in WHIR commitment checking
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootChild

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
set_option maxHeartbeats 2000000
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
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {tree expected dg : Output}
open HayateRustUllbcRootFrame (method commitment Batch element acc result Stored Frame Cursor Active)
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
variable {x : Batch}
open HayateRustUllbcRootLoads (load_root load_tree load_index load_count load_context preserve less lower upper)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcRootSelect (treePtr Pick Choice)
open HayateRustUllbcRootIndex (Index Count)

open HayateRustUllbcTargets (route resolved)

/-- Recover a nested source execution together with its writeback to the expected-root slot. -/
def Called (lib : Imports S) (cleanup : Dispose) (fuel depth j k : Nat) (mem : Heap)
    (s : S) (r : Next S) : Prop :=
  ∃ req after d final ans,
    depth = d+1 ∧ AtCall method j mem req after ∧
    HayateRustUllbcStack.Frame lib cleanup fuel d k s after req.values final ans r.state ∧
    r.receipt = some ⟨after,req,ans⟩ ∧
    (∀ z, final (.localSlot 0) = digest z →
       ans = ⟨digest z,[]⟩ ∧ r.heap = replace after (.localSlot 20) (digest z))

def link (j k l : Nat) :=
  match (raw method j).exit with
  | .call inv nxt _ => (inv.dest.direct == some 20 && route method j inv.func == some k) &&
      nxt == l
  | _ => false

theorem child (sel : k = 146 ∨ k = 147) (ok : link j k l = true)
    (hit : source method j = some (raw method j))
    (ran : block (handler lib cleanup fuel depth) cleanup method (raw method j) mem s = some r) :
    Called lib cleanup fuel depth j k mem s r ∧ r.pc = some l := by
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
  have dst : inv.dest.direct = some 20 := beq_iff_eq.mp slot
  rw [← num] at target
  obtain ⟨d,last,changed,answer,ret⟩ := HayateRustUllbcStackReturn.performed
    (by decide) (source_mem hit) term used target called
  refine ⟨⟨a,m,d,last,answer,ret.lower,⟨cur,inv,nxt,err,body,term,used⟩,
    ret.frame,ret.record,?_⟩,pc₀.symm.trans (congrArg some (beq_iff_eq.mp done))⟩
  intro z dig
  have val : answer = ⟨digest z,[]⟩ := by
    refine Option.some.inj (ret.frame.returned.symm.trans ?_)
    rcases sel with rfl|rfl
    · exact HayateRustUllbcDigestReturns.exported (by decide) dig
    · exact HayateRustUllbcBindBypass.exported dig
  refine ⟨val,?_⟩
  have changes := ret.updates
  rw [val] at changes
  cases changes
  rw [← out₀,HayateRustUllbcFixedResponses.local_write dst ret.assigned,val]

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootChild
