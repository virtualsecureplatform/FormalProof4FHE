module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedLoads

@[expose] public section
/-!
# Registers and borrowed slices in the source-selection loop
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedFrame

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
set_option maxHeartbeats 3200000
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
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

open HayateRustUllbcUsedModel
variable {f : Backend} {x : Data} {e : Entry} {use : Bool} {js : List Nat}
    {as₀ bs : List Nat} {prior : Output}

structure Live (x : Data) (base mem : Heap) : Prop where
  im : Mirror base mem
  src : mem (.localSlot 1) = .pointer x.columns.target (some x.size)
  used : mem (.localSlot 2) = .pointer x.mptr (some x.used.length)
  vals : mem (.localSlot 3) = .pointer x.vptr (some x.rows.length)

structure Carry (x : Data) (base mem : Heap) (n : Nat) : Prop extends Live x base mem where
  seen : mem (.localSlot 4) = bits (x.reps n)
  prev : mem (.localSlot 5) = baseValue (x.anchor n)
  checked : ∀ i, i < n → Checked x i

structure Loop (x : Data) (base mem : Heap) (n : Nat) : Prop extends Carry x base mem n where
  iter : mem (.localSlot 10) = x.columns.iterator n
  le : n ≤ x.size

structure Active (x : Data) (base mem : Heap) (n : Nat) (e : Entry) : Prop
    extends Carry x base mem n where
  iter : mem (.localSlot 10) = x.columns.iterator (n+1)
  row : x.columns.rows[n]? = some e

structure Focus (x : Data) (base mem : Heap) (n : Nat) (e : Entry) : Prop
    extends Active x base mem n e where
  number : mem (.localSlot 15) = .bits n
  elem : mem (.localSlot 16) = x.columns.ref n

structure Chosen (x : Data) (base mem : Heap) (n : Nat) (e : Entry) : Prop
    extends Focus x base mem n e where
  active : x.used[n]? = some true

structure Current (x : Data) (base mem : Heap) (n : Nat) (e : Entry) : Prop
    extends Chosen x base mem n e where
  context : mem (.localSlot 21) = digest e.result

/-- The first selected row has installed its context by the time
    representative lookup starts. The list still covers the old prefix. -/
structure Searching (x : Data) (base mem : Heap) (n : Nat) (e : Entry) : Prop
    extends Live x base mem where
  seen : mem (.localSlot 4) = bits (x.reps n)
  prev : mem (.localSlot 5) = baseValue (x.anchor (n+1))
  checked : ∀ i, i < n → Checked x i
  iter : mem (.localSlot 10) = x.columns.iterator (n+1)
  row : x.columns.rows[n]? = some e
  number : mem (.localSlot 15) = .bits n
  elem : mem (.localSlot 16) = x.columns.ref n
  active : x.used[n]? = some true
  pass : Compared x n e

structure Alias (x : Data) (base mem : Heap) (n : Nat) (e : Entry) (j : Nat) : Prop
    extends Searching x base mem n e where
  matchRoot : x.previous n = some j

theorem bound (hit : x.columns.rows[n]? = some e) : n < x.size :=
  (List.getElem?_eq_some_iff.mp hit).choose

theorem initial (f : Backend) (x : Data) (base : Heap) :
    Live x base (enter (method f) base x.args) := by
  cases f <;> exact ⟨mirror _ _ _,rfl,rfl,rfl⟩

theorem extend (hs : ∀ i, i < n → Checked x i) (ok : Checked x n) :
    ∀ i, i < n+1 → Checked x i := by
  intro i lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|rfl
  · exact hs i h
  exact ok

theorem pushable (st : Stored f x base) (hit : x.columns.rows[n]? = some e) :
    (x.reps n).length + 1 < 2^64 :=
  lt_of_le_of_lt (Nat.add_le_add_right (HayateRustUllbcUsedProperties.count x n) 1)
    (lt_of_le_of_lt (bound hit) st.sources.fits)

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedFrame
