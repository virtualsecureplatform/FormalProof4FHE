module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootBound

@[expose] public section
/-!
# Load the root field of the indexed WHIR commitment
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootCopy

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
open HayateRustUllbcHeap (operand)
open HayateRustUllbcMove (take)
open HayateRustUllbcRvalue (assign evaluate)

def entry := Place.index (.deref (.slot 3 73138) 48475) (.copy 43 827) 48280
def root := Place.field entry (.adt 820 none) 0 1221
def copy := Step.assign (.slot 42 1221) (.use (.copy root) true)

theorem loaded (ok : Stored x base) (fr : Checked x base mem n expected)
    (got : x.cs[n]? = some z) :
    step mem copy = some (replace mem (.localSlot 42) (digest z)) := by
  have ptr₀ : HayateRustUllbcHeap.address mem (.deref (.slot 3 73138) 48475) =
      some (.slice (address push x.commitments) x.cs.length) := by
    change (mem (.localSlot 3)).present.bind Datum.target = _
    rw [fr.cs]
    rfl
  have pos : HayateRustUllbcHeap.position mem (.copy 43 827) = some n := by
    rw [HayateRustUllbcHeap.position,fr.pos]
    rfl
  have addr : HayateRustUllbcHeap.address mem entry =
      some (element x.commitments x.cs.length n) := by
    rw [entry,HayateRustUllbcHeap.address,ptr₀]
    simp only [Option.bind_eq_bind,Option.bind_some,pos]
    rfl
  have rd : HayateRustUllbcHeap.read mem root = some (digest z) := by
    rw [HayateRustUllbcHeap.read,root,HayateRustUllbcHeap.address,addr]
    change (Address.field (element x.commitments x.cs.length n) (.adt 820 none) 0).load mem = _
    rw [Address.load,load_root ok fr.im got]
    rfl
  rw [copy,step,assign,evaluate,take,operand,rd]
  rfl

def ready (mem : Heap) (z : Output) :=
  let m := replace mem (.localSlot 42) (digest z)
  let rest := (raw method 22).body.drop 1
  ((rest.foldlM step m >>= fun c => prepare c (site method 22)).map Prod.snd).getD m

theorem moved (ok : Stored x base) (fr : Checked x base mem n expected)
    (got : x.cs[n]? = some z) :
    moves method 22 mem = some (request method 22 [ptr 20,ptr 42],ready mem z) := by
  let rest := (raw method 22).body.drop 1
  change ((step mem copy >>= fun m => rest.foldlM step m) >>=
    fun c => prepare c (site method 22)) = _
  rw [loaded ok fr got]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootCopy
