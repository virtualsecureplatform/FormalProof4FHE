module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixAvailable
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedControl

@[expose] public section
/-!
# Check control flow, live serializer tags and the nine projected hash events
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParameterSites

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
open HayateRustUllbcFixedSites (Stage Watch passing external)
variable {reg : Register} {ref : SiteRef} {op : Instruction} {ph : Phase}

def family := [plainDigest.id,matrixDigest.id]
def Selected (i : Nat) := i ∈ family

theorem cases_of (sel : Selected i) : i = 142 ∨ i = 71 := by
  simpa only [Selected,family,plainDigest.id,matrixDigest.id,List.mem_cons,List.not_mem_nil,or_false] using sel

def entering (i : Nat) : Option Nat → Stage
  | none => .done
  | some j =>
    if i = 71 then
      match j with
      | 10 | 13 => .fresh
      | 15 => .written
      | 16 | 17 | 18 => .done
      | _ => .start
    else
      match j with
      | 0 => .start
      | 14 | 16 | 18 | 24 | 25 => .written
      | 20 | 26 => .done
      | _ => .fresh

def during (i j k : Nat) :=
  match i,j with
  | 71,8 => if k ≤ 1 then Stage.start else .fresh
  | 71,13 => if k ≤ 1 then Stage.fresh else .written
  | 71,15 => if k ≤ 2 then Stage.written else .done
  | 142,0 => if k ≤ 5 then Stage.start else .fresh
  | 142,11 => if k ≤ 2 then Stage.fresh else .written
  | 142,22 => if k ≤ 1 then Stage.fresh else .written
  | 142,18 => if k ≤ 2 then Stage.written else .done
  | _,_ => entering i (some j)

def watch (i j k : Nat) : Watch :=
  match i,j with
  | 71,4 => if k = 0 then .off else .vector
  | 71,6 => if k ≤ 4 then .vector else .off
  | 142,4 => if k = 0 then .off else .stack
  | 142,7 => if k = 0 then .stack else .copied
  | 142,15 => if k = 0 then .off else .vector
  | 142,17 => if k ≤ 4 then .vector else .off
  | _,_ => .off

def needed (i : Nat) : Option Nat → Watch
  | some j => watch i j 0
  | none => .off

def sourceSlot (j : Nat) := j == 4 || j == 15

def viewOf (before after : Heap) (j : Nat) :=
  if sourceSlot j then after else before

def resultSlot (i : Nat) := if i = 71 then 3 else 21

def Tracked (i : Nat) (heap : Heap) (reg : Register) : Watch → Prop
  | .off => True
  | .stack => tagOrBits (heap (.localSlot 4)) = some (reg 4)
  | .copied => tagOrBits (heap (.localSlot 4)) = some (reg 10)
  | .vector => reg (resultSlot i) = 0

def Guard (i : Nat) (before after : Heap) (reg : Register) (j k : Nat) :=
  Tracked i (viewOf before after j) reg (watch i j k)

def Observed (i j k : Nat) (ref : SiteRef) : Prop :=
  (i = 142 ∧ j = 0 ∧ k = 5 ∧ ref = ⟨1,0,0⟩) ∨
  (i = 142 ∧ j = 11 ∧ k = 2 ∧ ref = ⟨2,0,22⟩) ∨
  (i = 142 ∧ j = 18 ∧ k = 2 ∧ ref = ⟨3,0,36⟩) ∨
  (i = 142 ∧ j = 22 ∧ k = 1 ∧ ref = ⟨4,0,44⟩) ∨
  (i = 142 ∧ j = 26 ∧ k = 0 ∧ ref = ⟨5,0,52⟩) ∨
  (i = 71 ∧ j = 8 ∧ k = 1 ∧ ref = ⟨1,0,16⟩) ∨
  (i = 71 ∧ j = 13 ∧ k = 1 ∧ ref = ⟨2,0,26⟩) ∨
  (i = 71 ∧ j = 15 ∧ k = 2 ∧ ref = ⟨3,0,30⟩) ∨
  (i = 71 ∧ j = 18 ∧ k = 0 ∧ ref = ⟨4,0,36⟩)

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩


def observed (i j k : Nat) (ref : SiteRef) : Bool :=
  @decide (Observed i j k ref) (by unfold Observed; infer_instance)

def copyFour : Rhs → Bool
  | .read 4 => true
  | _ => false

def resultTag (i j k : Nat) : Bool := (j == 4 || (i == 142 && j == 15)) && k == 0

def unwrapSite (i j : Nat) := (i == 142 && j == 17) || (i == 71 && j == 6)

def putOK (i j k d : Nat) (rhs : Rhs) :=
  (watch i j k == .off && watch i j (k+1) == .off && !resultTag i j k) ||
  (unwrapSite i j && decide (k < 4) && !(d == resultSlot i)) ||
  (i == 142 && j == 4 && k == 0 && d == 4) ||
  (i == 142 && j == 15 && k == 0 && d == 21) ||
  (i == 71 && j == 4 && k == 0 && d == 3) ||
  (i == 142 && j == 7 && k == 0 && d == 10 && copyFour rhs)

def returning (i j : Nat) := (i == 142 && j == 26) || (i == 71 && j == 18)

def siteOK (i : Nat) (bb : BasicBlock) (k : Nat) : Instruction → Bool
  | .put d rhs => putOK i bb.number k d rhs && during i bb.number k == during i bb.number (k+1)
  | .unwrap d => unwrapSite i bb.number && k == 4 && d == resultSlot i
  | .visit ref => observed i bb.number k ref && external i ref &&
      (!returning i bb.number || ((phases i bb)[k]?).any emit)
  | _ => false

def valid (i : Nat) (bb : BasicBlock) :=
  let ops := instructions i bb
  let j := bb.number
  noTrailer (siteHooks i j) &&
    (j == 7 || HayateRustUllbcForwardFrames.plain bb.exit) &&
    during i j 0 == entering i (some j) &&
    (!sourceSlot j || watch i j 0 == .off) &&
    ((targets bb.exit).all fun pc =>
      entering i pc == during i j ops.length && needed i pc == passing (watch i j ops.length) &&
        (sourceSlot j || needed i pc == .off)) &&
    ((List.range ops.length).all fun k => (ops[k]?).all (siteOK i bb k))

set_option maxHeartbeats 25000000 in
theorem verified :
    family.all (fun i =>
      (sourceBody i).blocks.all (valid i)) = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParameterSites
