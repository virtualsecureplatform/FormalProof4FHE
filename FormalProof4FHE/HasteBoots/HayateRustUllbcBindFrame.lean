module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindTransfer
public import FormalProof4FHE.HasteBoots.HayateRustUllbcContextFrame

@[expose] public section
/-!
# Preserve the borrowed digests, u32 fields, labels and closure arguments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindFrame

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
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcBindSites (Selected short warm)
open HayateRustUllbcForwardSites (sends)
open HayateRustUllbcContextFrame (afterMoves)
variable {idx size : Nat} {v₁ v₂ : Datum}

def args (i : Nat) (a b : Address) (idx size : Nat) (f g : Datum) :=
  [Datum.pointer a none,.pointer b none,.bits idx,.bits size] ++
    if i = helper105.id then [f,g] else []

def plainTag := Datum.array (encode (utf8 "HasteBoots WHIR group bound root v1"))
def liftTag := Datum.array (encode (utf8 "HasteBoots LiftWHIR bound root v2"))
def groupTag := Datum.array (encode (utf8 "HasteBoots LiftWHIR group bound root v2"))

/-- A borrowed context and tree may alias. The two group fields are u32. -/
structure Inputs (base mem : Heap) (a b : Address) (idx size : Nat) : Prop where
  im : Mirror base mem
  one : mem (.localSlot 1) = .pointer (address push a) none
  two : mem (.localSlot 2) = .pointer (address push b) none
  three : mem (.localSlot 3) = .bits idx
  four : mem (.localSlot 4) = .bits size

inductive Stage (idx size : Nat) : Nat → Option Nat → Heap → Prop
  | start {i m} : Stage idx size i (some 0) m
  | first {i m} (which : i = 147 ∨ i = 160) (one : size = 1) : Stage idx size i (some 1) m
  | skip {i m j} (which : i = 147 ∨ i = 160) (step : j = 2 ∨ j = 4) : Stage idx size i (some j) m
  | single {i m} (which : i = 147 ∨ i = 160) (one : size = 1) (zero : idx = 0) :
      Stage idx size i (some 3) m
  | group {i m} (which : i = 147 ∨ i = 160) : Stage idx size i (some 5) m
  | plain {m : Heap} (label : m (.localSlot 19) = plainTag) (slice : m (.localSlot 12) = view 19 35) :
      Stage idx size 147 (some 7) m
  | lift {m : Heap} (label : m (.localSlot 31) = liftTag) (slice : m (.localSlot 15) = view 31 33)
      (fun₀ : m (.localSlot 11) = ptr 5) : Stage idx size 160 (some 7) m
  | many {m : Heap} (label : m (.localSlot 33) = groupTag) (slice : m (.localSlot 24) = view 33 39)
      (fun₀ : m (.localSlot 20) = ptr 6) : Stage idx size 160 (some 8) m

structure Work (base mem : Heap) (a b : Address) (idx size i : Nat) (pc : Option Nat) : Prop
    extends Inputs base mem a b idx size where
  stage : Stage idx size i pc mem

theorem initial (sel : Selected i) :
    Work base (enter i base (args i a b idx size v₁ v₂)) a b idx size i (some 0) := by
  rcases HayateRustUllbcBindSites.cases_of sel with rfl|rfl|rfl <;>
    exact ⟨⟨mirror _ _ _,rfl,rfl,rfl,rfl⟩,.start⟩

open HayateRustUllbcEval (unsigned)
def equal (x y : Nat) :=
  (unsigned .u32 x == unsigned .u32 y).toNat

theorem equal_eq (x y : Nat) (lt : x < 2 ^ 32) (rt : y < 2 ^ 32) :
    equal x y = (x == y).toNat := by
  change (x % 2^32 == y % 2^32).toNat = _
  rw [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt rt]

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindFrame
