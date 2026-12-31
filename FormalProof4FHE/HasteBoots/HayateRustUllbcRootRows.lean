module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootNext

@[expose] public section
/-!
# Connect each nested root binder to the corresponding three slice elements
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootRows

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

open HayateRustUllbcRootChild (Called child)
open HayateRustUllbcRootMoves (values)
open HayateRustUllbcRootBound (Bound Checked)
open HayateRustUllbcRootCompare (Compared)
open HayateRustUllbcRootPush (Added)
open HayateRustUllbcRootTest (Test)
abbrev Compute := Output → Nat → Nat → Output
variable {f : Compute}

structure Inputs (x : Batch) (n : Nat) (tree : Output) (idx size : Nat) : Prop where
  treeAt : x.ts[n]? = some tree
  slotAt : x.slots[n]? = some idx
  sizeAt : x.counts[n]? = some size

def Row (x : Batch) (f : Compute) (n : Nat) (z : Output) : Prop :=
  ∃ tree idx size, Inputs x n tree idx size ∧ f tree idx size = z

def Prefix (x : Batch) (f : Compute) (n : Nat) : Prop :=
  ∀ m, m < n → ∃ z, x.cs[m]? = some z ∧ Row x f m z

theorem extend (pre : Prefix x f n) (got : x.cs[n]? = some z) (row : Row x f n z) :
    Prefix x f (n+1) := by
  intro m lt
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|smaller
  · exact ⟨z,got,row⟩
  exact pre m smaller

def binder (x : Batch) : Nat := if x.lift then 146 else 147

/-- A hook for the already-verified internal binders. It is only invoked on an
    actual child frame and the values read from the entry heap. -/
def Binders (lib : Imports S) (cleanup : Dispose) (fuel : Nat) (x : Batch) (base : Heap)
    (f : Compute) : Prop :=
  ∀ ⦃n tree idx size after d s final ans t⦄, Inputs x n tree idx size → Mirror base after →
    HayateRustUllbcStack.Frame lib cleanup fuel d (binder x) s after (values x n idx size)
      final ans t → final (.localSlot 0) = digest (f tree idx size)

theorem step_row (bind : Binders lib cleanup fuel x base f)
    (fr : Count x base mem n d idx)
    (called : Called lib cleanup fuel depth j (binder x) mem s r)
    (sent : ∀ {size req after}, x.counts[n]? = some size → AtCall method j mem req after →
      req.values = values x n idx size ∧ Active x base after n) :
    ∃ z, Row x f n z ∧ Bound x base r.heap n z := by
  obtain ⟨tree,atTree⟩ : ∃ tree, x.ts[n]? = some tree := ⟨_,List.getElem?_eq_getElem fr.trees⟩
  obtain ⟨size,atSize⟩ : ∃ size, x.counts[n]? = some size := ⟨_,List.getElem?_eq_getElem fr.sizes⟩
  have inputs : Inputs x n tree idx size := ⟨atTree,fr.indices,atSize⟩
  obtain ⟨req,after,d,last,answer,_,arg,frame,_,done⟩ := called
  obtain ⟨args,active⟩ := sent atSize arg
  rw [args] at frame
  have dig := bind inputs active.im frame
  obtain ⟨_,eq⟩ := done _ dig
  rw [eq]
  exact ⟨_,⟨_,_,_,inputs,rfl⟩,HayateRustUllbcRootBound.set active⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootRows
