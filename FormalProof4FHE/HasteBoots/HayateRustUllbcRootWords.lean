module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootIndex

@[expose] public section
/-!
# Copy both u32 words from the actual indexed slice elements
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootWords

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

open HayateRustUllbcHeap (operand)
open HayateRustUllbcMove (take)
open HayateRustUllbcRvalue (assign evaluate)
variable {ty i₀ j₀ q₀ val : Nat}

def src (i ty j : Nat) := Place.index (.deref (.slot i ty) 48123) (.copy j 827) 4475
def copy (i ty j dst : Nat) := Step.assign (.slot dst 4475) (.use (.copy (src i ty j)) true)

theorem word (p₀ : mem (.localSlot i₀) = .pointer (address push a) (some k))
    (at₀ : mem (.localSlot j₀) = .bits n)
    (got : (element a k n).load mem = some (.bits val)) :
    step mem (copy i₀ ty j₀ q₀) = some (replace mem (.localSlot q₀) (.bits val)) := by
  have ptr : HayateRustUllbcHeap.address mem (.deref (.slot i₀ ty) 48123) =
      some (.slice (address push a) k) := by
    change (mem (.localSlot i₀)).present.bind Datum.target = _
    rw [p₀]
    rfl
  have pos : HayateRustUllbcHeap.position mem (.copy j₀ 827) = some n := by
    rw [HayateRustUllbcHeap.position,at₀]
    rfl
  have addr : HayateRustUllbcHeap.address mem (src i₀ ty j₀) = some (element a k n) := by
    rw [src,HayateRustUllbcHeap.address,ptr]
    simp only [Option.bind_eq_bind,Option.bind_some,pos]
    rfl
  have rd : HayateRustUllbcHeap.read mem (src i₀ ty j₀) = some (.bits val) := by
    rw [HayateRustUllbcHeap.read,addr]
    exact got
  rw [copy,step,assign,evaluate,take,operand,rd]
  rfl

theorem index (ok : Stored x base) (fr : Index x base mem n d)
    (got : x.slots[n]? = some idx) :
    step mem (copy 5 55705 (d+3) (d+2)) = some (replace mem (.localSlot (d+2)) (.bits idx)) :=
  word fr.ix fr.slot (load_index ok fr.im got)

theorem count (ok : Stored x base) (fr : Count x base mem n d idx)
    (got : x.counts[n]? = some size) :
    step mem (copy 6 73139 (d+7) (d+6)) = some (replace mem (.localSlot (d+6)) (.bits size)) :=
  word fr.sz fr.pos (load_count ok fr.im got)

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootWords
