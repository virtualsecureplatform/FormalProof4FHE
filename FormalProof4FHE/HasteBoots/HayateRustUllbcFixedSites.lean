module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedExecution

@[expose] public section
/-!
# Check all owner transitions, result tags and monitored positions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedSites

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
open HayateRustUllbcFixedServices
open HayateRustUllbcFixedCalls (raw site calls request response answering)
open HayateRustUllbcFixedSteps (next dst Ran shape called moves)
open HayateRustUllbcEffects (Path Change follow destination)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcFixedVisible (Visible Encoded visible live_value)
open HayateRustUllbcEffects (local_unchanged)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcFixedFrame (Frame Captured Ready Start Retry Written ptr view zeros rootAt)
open HayateRustUllbcFixedResponses (replied assigned_result plain enabled Recorded marked Advanced afterMoves)
open HayateRustUllbcFixedBorrows (stack_moves vec_moves fast slow cleared)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll Register Rhs)
open HayateRustUllbcForwardSites (emit)

open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcSchedule (clear)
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
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {changes : List Change} {path : Path} {root : Root} {form : HayateRustUllbc.Field}
variable {n₀ d₀ : Nat} {bytes words : Bytes} {z : Output}
variable {ph : Phase} {ref job : SiteRef} {op : Instruction} {how : Poll} {fn : String}
    {rhs : Rhs} {svc svc₀ : Service} {seg : Segment} {writes : List Write}
    {reg tags : Register} {e : End}
/-- Distinguish the four possible states of the local hash owner.
    A visit changes the projected owner before the ULLBC call result
    is assigned to its destination. -/
inductive Stage
  | start
  | fresh
  | written
  | done
  deriving DecidableEq

def entering : Option Nat → Stage
  | some 0 => .start
  | some 15 | some 17 | some 19 | some 24 | some 25 => .written
  | some 22 | some 26 | none => .done
  | _ => .fresh

def during (j k : Nat) :=
  match j with
  | 0 => if k ≤ 5 then Stage.start else .fresh
  | 12 => if k ≤ 2 then Stage.fresh else .written
  | 21 => if k ≤ 1 then Stage.fresh else .written
  | 19 => if k ≤ 2 then Stage.written else .done
  | _ => entering (some j)

/-- The two result tags observed in this frame. On the stack path
    the discriminant moves from slot six into slot twelve. -/
inductive Watch
  | off
  | stack
  | copied
  | vector
  deriving DecidableEq

def watch (j k : Nat) : Watch :=
  match j with
  | 7 => if k ≤ 11 then .off else .stack
  | 8 => if k = 0 then .stack else .copied
  | 13 => if k ≤ 6 then .off else .vector
  | 16 => if k ≤ 4 then .vector else .off
  | _ => .off

def needed : Option Nat → Watch
  | some j => watch j 0
  | none => .off

def passing : Watch → Watch
  | .copied => .off
  | q => q

def sourceSlot (j : Nat) := j == 7 || j == 13

def viewOf (before after : Heap) (j : Nat) :=
  if sourceSlot j then after else before

def Tracked (heap : Heap) (reg : Register) : Watch → Prop
  | .off => True
  | .stack => tagOrBits (heap (.localSlot 6)) = some (reg 6)
  | .copied => tagOrBits (heap (.localSlot 6)) = some (reg 12)
  | .vector => reg 23 = 0

def Guard (before after : Heap) (reg : Register) (j k : Nat) :=
  Tracked (viewOf before after j) reg (watch j k)
def Observed (j k : Nat) (ref : SiteRef) : Prop :=
  (j = 0 ∧ k = 5 ∧ ref = ⟨1,0,0⟩) ∨
  (j = 12 ∧ k = 2 ∧ ref = ⟨2,0,24⟩) ∨
  (j = 19 ∧ k = 2 ∧ ref = ⟨3,0,38⟩) ∨
  (j = 21 ∧ k = 1 ∧ ref = ⟨4,0,42⟩) ∨
  (j = 26 ∧ k = 0 ∧ ref = ⟨5,0,52⟩)

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def observed (j k : Nat) (ref : SiteRef) : Bool :=
  @decide (Observed j k ref) (by unfold Observed; infer_instance)

def external (i : Nat) (ref : SiteRef) :=
  match target i ref with
  | .foreign _ => true
  | _ => false

def copySix : Rhs → Bool
  | .read 6 => true
  | _ => false

def resultTag (j k : Nat) : Bool := (j == 7 && k == 11) || (j == 13 && k == 6)

def putOK (j k d : Nat) (rhs : Rhs) :=
  (watch j k == .off && watch j (k+1) == .off && !resultTag j k) ||
  (j == 16 && decide (k < 4) && !(d == 23)) ||
  (j == 7 && k == 11 && d == 6) ||
  (j == 13 && k == 6 && d == 23) ||
  (j == 8 && k == 0 && d == 12 && copySix rhs)

def siteOK (i : Nat) (bb : BasicBlock) (k : Nat) : Instruction → Bool
  | .put d rhs => putOK bb.number k d rhs && during bb.number k == during bb.number (k+1)
  | .unwrap d => bb.number == 16 && k == 4 && d == 23
  | .visit ref => observed bb.number k ref && external i ref &&
      (bb.number != 26 || ((phases i bb)[k]?).any emit)
  | _ => false

def valid (i : Nat) (bb : BasicBlock) :=
  let ops := instructions i bb
  let j := bb.number
  noTrailer (siteHooks i j) &&
    (j == 8 || HayateRustUllbcForwardFrames.plain bb.exit) &&
    during j 0 == entering (some j) &&
    (!sourceSlot j || watch j 0 == .off) &&
    ((targets bb.exit).all fun pc =>
      entering pc == during j ops.length && needed pc == passing (watch j ops.length) &&
        (sourceSlot j || needed pc == .off)) &&
    ((List.range ops.length).all fun k => (ops[k]?).all (siteOK i bb k))

set_option maxHeartbeats 25000000 in
theorem verified :
    HayateRustUllbcFixedServices.methods.all (fun i =>
      (sourceBody i).blocks.all (valid i)) = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedSites
