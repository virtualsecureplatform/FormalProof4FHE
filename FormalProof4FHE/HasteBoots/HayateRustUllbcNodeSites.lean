module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeExecution

@[expose] public section
/-!
# Certify the owner transitions, bounds checks and six visits of a node hash
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeSites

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
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcFixedCalls (raw site)
open HayateRustUllbcDigestAdapters (view equal field)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open TranscriptFrame (littleEndian)
open HayateRustUllbcNodeServices (method libraryAt decl response request calls answering)
open HayateRustUllbcNodeSteps (next dst moves Ran called shape)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcFixedFrame (rootAt ptr)
open HayateRustUllbcHashState (message)
open HayateRustUllbcNodeFields (Args Pair Started Encoded Updated assigned afterMoves Recorded)
open HayateRustUllbcNodeHeader (Checked headerBlocks toBlock assembled address₆)
open HayateRustUllbcNodeFields (created converted)
open HayateRustUllbcDigestAdapters (as_ref moved_bytes)
open HayateRustUllbcNodeAbsorb (pair_after absorb)
open HayateRustUllbcNodeChildren (Borrowed left_view left_update right_view right_update)
open HayateRustUllbcNodeResult (reset drop_hash result)
open HayateRustUllbcNodeHeader (start progress)
open HayateRustUllbcNodeAbsorb (first)
open HayateRustUllbcNodeFields (entered)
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
open HayateRustUllbcFixedSites (external)
open HayateRustUllbcNodeExecution (Frame marked Advanced)
open HayateRustUllbcReceipt (atState)
open HayateRustUllbcOperands (Operands)
open HayateRustUllbcEvent (Event)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWorkerTargets (resolve)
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
variable {codec : Codec} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {x₀ x₁ : Output} {lv : Fin 256} {ix : Fin (2^32)}
variable {q : Args} {init : Heap}
variable {ph : Phase} {ref job : SiteRef} {op : Instruction} {how : Poll} {fn : String}
    {rhs : Rhs} {svc svc₀ : Service} {seg : Segment} {writes : List Write}
    {reg tags : Register} {e : End}
/-- Track the owner of the SHAKE history across the five foreign
    calls. The sixth visit is a return marker with no heap effect. -/
inductive Stage
  | start
  | fresh
  | header
  | left
  | both
  | done
  deriving DecidableEq

def entering : Option Nat → Stage
  | some 0 => .start
  | some 11 | some 12 => .header
  | some 13 | some 14 => .left
  | some 15 => .both
  | some 16 | some 17 | none => .done
  | _ => .fresh

def during (j k : Nat) :=
  match j with
  | 0 => if k ≤ 6 then Stage.start else .fresh
  | 10 => if k ≤ 5 then Stage.fresh else .header
  | 12 => if k ≤ 1 then Stage.header else .left
  | 14 => if k ≤ 1 then Stage.left else .both
  | 15 => if k ≤ 2 then Stage.both else .done
  | _ => entering (some j)

/-- Only one integer register at a time is needed for each of the
    four generated bounds checks on the index bytes. -/
def watch : Nat → Nat → Option (Nat × Nat)
  | 4,12 => some (16,0)
  | 4,13 => some (17,1)
  | 7,4 => some (19,1)
  | 7,5 => some (20,1)
  | 8,4 => some (22,2)
  | 8,5 => some (23,1)
  | 9,4 => some (25,3)
  | 9,5 => some (26,1)
  | _,_ => none

def Guard (reg : Register) (j k : Nat) :=
  ∀ d n, watch j k = some (d,n) → reg d = n

def reflects (o : Option (Nat × Nat)) : End → Bool
  | .check test expected .. => o == (test.direct.map fun d => (d,expected.toNat)) &&
      test.direct.isSome
  | .bool .. | .switchInt .. => false
  | _ => true
def Observed (j k : Nat) (ref : SiteRef) : Prop :=
  (j = 0 ∧ k = 6 ∧ ref = ⟨1,0,0⟩) ∨
  (j = 10 ∧ k = 5 ∧ ref = ⟨2,0,20⟩) ∨
  (j = 12 ∧ k = 1 ∧ ref = ⟨3,0,24⟩) ∨
  (j = 14 ∧ k = 1 ∧ ref = ⟨4,0,28⟩) ∨
  (j = 15 ∧ k = 2 ∧ ref = ⟨5,0,30⟩) ∨
  (j = 17 ∧ k = 0 ∧ ref = ⟨6,0,34⟩)

local instance : DecidableEq SiteRef := by
  intro x y
  rcases x with ⟨l,f,n⟩
  rcases y with ⟨l',f',n'⟩
  exact decidable_of_iff (l = l' ∧ f = f' ∧ n = n')
    ⟨by rintro ⟨rfl,rfl,rfl⟩; rfl,SiteRef.mk.inj⟩

def observed (j k : Nat) (ref : SiteRef) : Bool :=
  @decide (Observed j k ref) (by unfold Observed; infer_instance)

def siteOK (bb : BasicBlock) (k : Nat) : Instruction → Bool
  | .put .. => during bb.number k == during bb.number (k+1)
  | .visit ref => observed bb.number k ref && external method ref &&
      (bb.number != 17 || ((phases method bb)[k]?).any emit)
  | _ => false

def valid (bb : BasicBlock) :=
  let ops := instructions method bb
  let j := bb.number
  noTrailer (siteHooks method j) &&
    reflects (watch j ops.length) bb.exit &&
    during j 0 == entering (some j) &&
    watch j 0 == none &&
    ((targets bb.exit).all fun pc => entering pc == during j ops.length) &&
    ((List.range ops.length).all fun k => (ops[k]?).all (siteOK bb k))

theorem verified : (sourceBody method).blocks.all valid = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeSites
