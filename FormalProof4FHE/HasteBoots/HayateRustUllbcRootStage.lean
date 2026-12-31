module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootRows

@[expose] public section
/-!
# Block invariants for the complete root-checking routine
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootStage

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
open HayateRustUllbcRootRows (Compute Inputs Row Prefix extend binder Binders step_row)
variable {f : Compute}
inductive At (x : Batch) (f : Compute) (base mem : Heap) (n : Nat) : Option Nat → Prop where
  | begin₀ (fr : Frame x base mem) (zero : n = 0) :
      At x f base mem n (some 0)
  | alloc (fr : Frame x base mem) (zero : n = 0) (len : mem (.localSlot 9) = .bits x.cs.length) :
      At x f base mem n (some 2)
  | init (fr : Frame x base mem) (zero : n = 0) (empty : mem (.localSlot 8) = .vector []) :
      At x f base mem n (some 4)
  | head (fr : Cursor x base mem n) :
      At x f base mem n (some 5)
  | test (fr : Test x base mem n) :
      At x f base mem n (some 7)
  | active (fr : Active x base mem n) :
      At x f base mem n (some 10)
  | exit (fr : Cursor x base mem n) (eq : n = x.cs.length) :
      At x f base mem n (some 11)
  | pick (fr : Pick x base mem n) :
      At x f base mem n (some 12)
  | liftChoice (mode : x.lift = true) (fr : Choice x base mem n) :
      At x f base mem n (some 13)
  | plainChoice (mode : x.lift = false) (fr : Choice x base mem n) :
      At x f base mem n (some 14)
  | liftIndex (mode : x.lift = true) (fr : Index x base mem n 22) :
      At x f base mem n (some 15)
  | plainIndex (mode : x.lift = false) (fr : Index x base mem n 32) :
      At x f base mem n (some 16)
  | liftCount (mode : x.lift = true) {idx : Nat} (fr : Count x base mem n 22 idx) :
      At x f base mem n (some 17)
  | plainCount (mode : x.lift = false) {idx : Nat} (fr : Count x base mem n 32 idx) :
      At x f base mem n (some 18)
  | liftDone {z : Output} (row : Row x f n z) (fr : Bound x base mem n z) :
      At x f base mem n (some 19)
  | plainDone {z : Output} (row : Row x f n z) (fr : Bound x base mem n z) :
      At x f base mem n (some 20)
  | bound {z : Output} (row : Row x f n z) (fr : Bound x base mem n z) :
      At x f base mem n (some 21)
  | checked {z : Output} (row : Row x f n z) (fr : Checked x base mem n z) :
      At x f base mem n (some 22)
  | compared {expected z : Output} (row : Row x f n expected)
      (got : x.cs[n]? = some z) (fr : Compared x base mem n expected z) :
      At x f base mem n (some 23)
  | accepted {z : Output} (row : Row x f n z) (got : x.cs[n]? = some z)
      (fr : Active x base mem n) (root : mem (.localSlot 42) = digest z) :
      At x f base mem n (some 25)
  | added {z : Output} (row : Row x f n z) (got : x.cs[n]? = some z) (fr : Added x base mem n) :
      At x f base mem n (some 27)
  | fail :
      At x f base mem n (some 24)
  | dropped (bad : success (mem (.localSlot 0)) = false) :
      At x f base mem n (some 26)
  | returned (eq : n = x.cs.length) (ret : mem (.localSlot 0) = result x.cs) :
      At x f base mem n none
  | rejected (bad : success (mem (.localSlot 0)) = false) :
      At x f base mem n none

def nextIndex (j n : Nat) := if j = 27 then n+1 else n

def Reached (x : Batch) (f : Compute) (base mem : Heap) (n : Nat) (pc : Option Nat) :=
  Prefix x f n ∧ At x f base mem n pc

theorem begin₀ (x : Batch) (f : Compute) (base : Heap) :
    Reached x f base (enter method base x.args) 0 (some 0) :=
  ⟨fun m lt => (Nat.not_lt_zero m lt).elim,.begin₀ (HayateRustUllbcRootFrame.first x) rfl⟩

theorem complete (stage : Reached x f base mem n none)
    (good : success (mem (.localSlot 0)) = true) :
    mem (.localSlot 0) = result x.cs ∧ Prefix x f x.cs.length := by
  obtain ⟨pre,at₀⟩ := stage
  cases at₀ with
  | returned eq ret => exact ⟨ret,eq ▸ pre⟩
  | rejected bad => simp [bad] at good

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootStage
