module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathKeys

@[expose] public section
/-!
# Collect the node requests from a raw Merkle execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathWalk

open HayateRustSource (sourceBody count siteHooks)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbcMerkleEntry (Layout method raw Context Accept proceed tested top)
open HayateRustUllbcMerkleQueries (Validated)
open HayateRustUllbcMerkleCursor (Cursor)
open HayateRustUllbcHashState (digest Output Read)
open HayateRustUllbcFixedVisible (Visible visible)
open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcRelocate (address value push map_eq)
open HayateRustUllbcMirror (Mirror mirror enter)
open HayateRustUllbcStore (replace write store load_store)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcDriver (Handler Next Receipt block run invoke call answer)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcStack (Imports handler)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcTableServices (Eval)
open HayateRustUllbcNodeServices (libraryAt)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcBranchReads (present read_slot)
open HayateRustUllbcPathData (Row Rows row vector path digests Tree Valid vector_owned
  owned_value path_owned digests_owned digest_owned pointed)
open HayateRustUllbcPathPlan (Event pair single single_fields Separate Pairs Layers TreePlan parents)
open HayateRustUllbcPathOrder (Sorted Small Earlier successors ordered parents_sorted
  parents_small levels bounded distinct)
open HayateRustUllbcPathKeys (Fits faithful unique)
open HayateRustUllbcPhases (phases instructions Phase)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcNodeFields (Args)
open HayateRustUllbcFixedCalls (site)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n m d u t₀ x y z fuel depth gas ix : Nat}
    {bb : BasicBlock} {inv : Invocation} {l : Layout} {req : Request} {ans : Reply}
    {base mem post after out cur changed : Heap} {r : Next S} {s t : S} {pc : Option Nat}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {eval : Eval} {codec : Codec} {read : Read} {addr a b : Address}
    {vs xs₀ : List Datum} {val : Datum} {rc : Option Receipt}
    {a₀ b₀ g first second root parent : Output} {aux restAux leaves : List Output}
variable {q : Tree} {e e' : Row} {xs ys rows current prev todo : Rows}
    {level height layer idx pos start seen size : Nat}
variable {ev ev' : Event} {es events more later past : List Event}
/-- A recorded Rust node call with its post-move heap. Both
    operands are dereferenced in this heap, before relocation. -/
def Recorded (r : Next S) (ev : Event) :=
  ∃ after req, ∃ q : Args,
    r.receipt = some ⟨after,req,⟨digest ev.result,[]⟩⟩ ∧
    req.values = q.values ∧ q.references after ∧
    q.level.val = ev.level % 256 ∧ q.index.val = ev.index % 2^32 ∧
    q.first = ev.left ∧ q.second = ev.right

/-- Five live scalars are read from stored data. The receipt-free
    instruction prefix fixes their values even if they move later in
    the block. The other live inputs read lengths or metadata. -/
def Copied (j k d : Nat) (mem : Heap) :=
  ∀ svc out, ((phases method (raw j)).take (k+1)).foldlM (tick svc) mem = some out →
    ∃ x, out (.localSlot d) = .bits x

def Facts (j : Nat) (mem post : Heap) : Prop :=
  match j with
  | 2 => post (.localSlot 8) = .bits 0
  | 3 | 29 | 78 => False
  | 20 => Copied 20 0 22 mem
  | 32 => Copied 32 0 32 mem
  | 69 => Copied 69 1 75 mem
  | 75 => Copied 75 0 155 mem
  | 92 => Copied 92 0 93 mem
  | 79 => ∀ d ∈ [2,59,60], post (.localSlot d) = mem (.localSlot d)
  | _ => True

def Emits (j : Nat) (r : Next S) (es : List Event) :=
  if j = 103 then ∃ ev, es = [ev] ∧ Recorded r ev else es = []

/-- A successful raw run with the ordered list of node calls. There
    is no untrusted input tape. Every edge includes the executed
    source block and the corresponding observation. -/
inductive Walk (h : Handler S) (cleanup : Dispose) :
    Option Nat → Heap → S → List Event → Prop
  | done {mem : Heap} {s : S} (vote : mem (.localSlot 0) = .bits 1) :
      Walk h cleanup none mem s []
  | step {j : Nat} {mem : Heap} {s : S} {r : Next S} {here more : List Event}
      (ran : block h cleanup method (raw j) mem s = some r)
      (facts : Facts j mem r.heap) (log : Emits j r here)
      (tail : Walk h cleanup r.pc r.heap r.state more) :
      Walk h cleanup (some j) mem s (here ++ more)
theorem plain (ran : block h cleanup method (raw j) mem s = some r)
    (facts : Facts j mem r.heap) (quiet : j ≠ 103)
    (tail : Walk h cleanup r.pc r.heap r.state es) :
    Walk h cleanup (some j) mem s es :=
  Walk.step (here := []) ran facts (by rw [Emits,ite_eq_right quiet]) tail

theorem uncons (walk : Walk h cleanup (some bb.number) mem s es)
    (hit : source method bb.number = some bb)
    (ran : block h cleanup method bb mem s = some r) :
    Facts bb.number mem r.heap ∧ ∃ here more, es = here ++ more ∧
      Emits bb.number r here ∧ Walk h cleanup r.pc r.heap r.state more := by
  cases walk with
  | step used facts log tail =>
    rw [raw,hit,Option.getD_some] at used
    cases Option.some.inj (used.symm.trans ran)
    exact ⟨facts,_,_,rfl,log,tail⟩

def PathRun (codec : Codec) (eval : Eval) (p : Local) (orders : Order S)
    (read : Read) (env : Handler S) (cleanup : Dispose) (fuel depth : Nat) :=
  handler (libraryAt codec eval p orders read env) cleanup fuel depth
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathWalk
