module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootFrame

@[expose] public section
/-!
# Read indexed commitments, tree roots and group fields through relocated references
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootLoads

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

theorem load_at {A : Type} {f : A → Datum} {xs : List A} {obj : A}
    (im : Mirror base mem) (got : (Address.slice a xs.length).load base =
      some (.array (xs.map f))) (ix : xs[n]? = some obj)
    (live : (f obj).present = some (f obj)) (same : value push (f obj) = f obj) :
    (element a xs.length n).load mem = some (f obj) := by
  change (address push (.element (.slice a xs.length) n)).load mem = _
  rw [im.load]
  have ok : (Address.element (.slice a xs.length) n).load base = some (f obj) := by
    rw [Address.load,got]
    change (do let v ← (xs.map f)[n]?; v.present) = _
    rw [List.getElem?_map,ix]
    exact live
  rw [ok,Option.map_some,same]

theorem fixed_commit (z : Output) : value push (commitment z) = commitment z := by
  change Datum.data 820 none [value push (digest z)] = _
  rw [relocated]
  rfl

theorem load_root (ok : Stored x base) (im : Mirror base mem) (got : x.cs[n]? = some z) :
    (element x.commitments x.cs.length n).load mem = some (commitment z) :=
  load_at im ok.commitments got rfl (fixed_commit z)

theorem load_tree (ok : Stored x base) (im : Mirror base mem) (got : x.ts[n]? = some z) :
    (element x.trees x.ts.length n).load mem = some (digest z) :=
  load_at im ok.trees got rfl (relocated push z)

theorem load_context (ok : Stored x base) (im : Mirror base mem) :
    (address push x.context).load mem = some (digest x.ctx) := by
  rw [im.load,ok.context,Option.map_some,relocated]

theorem load_index (ok : Stored x base) (im : Mirror base mem) (got : x.slots[n]? = some idx) :
    (element x.indices x.slots.length n).load mem = some (.bits idx) :=
  load_at im ok.indices got rfl rfl

theorem load_count (ok : Stored x base) (im : Mirror base mem) (got : x.counts[n]? = some size) :
    (element x.sizes x.counts.length n).load mem = some (.bits size) :=
  load_at im ok.sizes got rfl rfl

/-- Replacing temporary slots never changes an older caller frame. -/
theorem preserve (im : Mirror base mem) (d : Nat) (v : Datum) :
    Mirror base (replace mem (.localSlot d) v) := by
  intro q
  refine Eq.trans ?_ (im q)
  cases q <;> rfl

def less (m n : Nat) := (HayateRustWordEval.apply (BitVec.ofNat 64 m) (BitVec.ofNat 64 n) .lt).toNat
theorem less_eq {m n : Nat} (l : m < 2^64) (r : n < 2^64) :
    less m n = (decide (m < n)).toNat := by
  rw [less,HayateRustWordEval.apply,HayateRustWordEval.flag_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r]

theorem lower {m n : Nat} (l : m < 2^64) (r : n < 2^64) (ok : less m n = 1) : m < n := by
  rw [less_eq l r] at ok
  simpa using ok

theorem upper {m n : Nat} (l : m < 2^64) (r : n < 2^64) (ok : less m n = 0) : n ≤ m := by
  rw [less_eq l r] at ok
  simpa using ok

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootLoads
