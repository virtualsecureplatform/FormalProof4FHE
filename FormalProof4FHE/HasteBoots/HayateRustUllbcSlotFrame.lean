module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotProtection

@[expose] public section
/-!
# Range and digest invariants for stacked slot commitments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFrame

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
variable {idx size : Nat} {expected dg : Output}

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

open HayateRustUllbcStackedServices (span)
abbrev method := slotDigests.id

structure Input where
  holder : Address
  ctx : Output
  count : Nat

def Input.args (x : Input) := [Datum.pointer x.holder none,.bits x.count]
def Input.target (x : Input) := address push x.holder
def Input.slice (x : Input) := Datum.pointer (field x.target) (some 64)

variable {x : Input}

structure Stored (x : Input) (base : Heap) : Prop where
  data : x.holder.load base = some (digest x.ctx)
  fits : x.count < 2^64

structure Live (x : Input) (base mem : Heap) : Prop where
  im : ∀ q, value push (base q) ≠ .vacant → mem (push q) = value push (base q)
  arg : mem (.localSlot 1) = .pointer x.target none

theorem first (x : Input) : Live x base (enter method base x.args) :=
  ⟨fun q _ => mirror _ _ _ q,rfl⟩

theorem load (st : Stored x base) (alive : Live x base mem) :
    x.target.load mem = some (digest x.ctx) := by
  apply HayateRustUllbcSlotProtection.kept_load (mem := enter method base x.args) _ x.holder
  · rw [(mirror _ _ _).load,st.data]
    rfl
  intro q
  rw [mirror _ _ _ q]
  exact alive.im q

def tag := utf8 "HasteBoots StackedVirtualPcs slot v16"
def material (x : Input) := tag ++ List.ofFn x.ctx
def messageOf (x : Input) (n : Nat) := material x ++ littleEndian 8 n
def result (read : Read) (x : Input) (n : Nat) := read .shake (messageOf x n)
def wrap (z : Output) := Datum.data 74 none [digest z]
def roots (read : Read) (x : Input) (n : Nat) := (List.range n).map (result read x)
def vector (read : Read) (x : Input) (n : Nat) := (roots read x n).map wrap

theorem more (read : Read) (x : Input) (n : Nat) :
    vector read x (n+1) = vector read x n ++ [wrap (result read x n)] := by
  simp [vector,roots,List.range_succ]

theorem vector_length (read : Read) (x : Input) (n : Nat) :
    (vector read x n).length = n := by simp [vector,roots]

def route := [0,2,4,7,8,9,10,12,14,16,17,18,19,20,21,22]

def successor (x : Input) (n : Nat) : Nat → Option Nat
  | 0 => some 2 | 2 => some 4 | 4 => some 7 | 7 => some 8
  | 8 => if n < x.count then some 10 else some 9
  | 10 => some 12 | 12 => some 14 | 14 => some 16 | 16 => some 17 | 17 => some 18
  | 18 => some 19 | 19 => some 20 | 20 => some 21 | 21 => some 22 | 22 => some 7
  | _ => none

def cursor (n j : Nat) := if j = 22 then n+1 else n

structure Loop (x : Input) (base : Heap) (read : Read) (mem : Heap) (n : Nat) : Prop
    extends Live x base mem where
  seen : mem (.localSlot 3) = .vector (vector read x n)
  iter : mem (.localSlot 8) = span n x.count
  le : n ≤ x.count

structure Active (x : Input) (base : Heap) (read : Read) (mem : Heap) (n : Nat) : Prop
    extends Live x base mem where
  seen : mem (.localSlot 3) = .vector (vector read x n)
  iter : mem (.localSlot 8) = span (n+1) x.count
  lt : n < x.count

inductive Phase (x : Input) (base : Heap) (read : Read) (mem : Heap) (n : Nat) :
    Option Nat → Prop
  | init (alive : Live x base mem) (count : mem (.localSlot 2) = .bits x.count)
      (start : n = 0) : Phase x base read mem n (some 0)
  | allocated (alive : Live x base mem) (count : mem (.localSlot 2) = .bits x.count)
      (empty : mem (.localSlot 3) = .vector []) (start : n = 0) : Phase x base read mem n (some 2)
  | range (alive : Live x base mem) (empty : mem (.localSlot 3) = .vector [])
      (iter : mem (.localSlot 5) = span 0 x.count) (start : n = 0) : Phase x base read mem n (some 4)
  | loop (fr : Loop x base read mem n) : Phase x base read mem n (some 7)
  | someIndex (fr : Active x base read mem n) (index : mem (.localSlot 9) = .data 194 (some 1) [.bits n]) :
      Phase x base read mem n (some 8)
  | noIndex (seen : mem (.localSlot 3) = .vector (vector read x n))
      (index : mem (.localSlot 9) = .data 194 (some 0) []) (final : n = x.count) :
      Phase x base read mem n (some 8)
  | returning (seen : mem (.localSlot 3) = .vector (vector read x n)) (final : n = x.count) :
      Phase x base read mem n (some 9)
  | chosen (fr : Active x base read mem n) (index : mem (.localSlot 9) = .data 194 (some 1) [.bits n]) :
      Phase x base read mem n (some 10)
  | new (fr : Active x base read mem n) (index : mem (.localSlot 13) = .bits n)
      (hash : mem (.localSlot 14) = owner .shake []) : Phase x base read mem n (some 12)
  | tagged (fr : Active x base read mem n) (index : mem (.localSlot 13) = .bits n)
      (hash : mem (.localSlot 14) = owner .shake tag) : Phase x base read mem n (some 14)
  | borrowed (fr : Active x base read mem n) (index : mem (.localSlot 13) = .bits n)
      (hash : mem (.localSlot 14) = owner .shake tag)
      (r : mem (.localSlot 21) = ptr 14) (v : mem (.localSlot 23) = x.slice) :
      Phase x base read mem n (some 16)
  | chained (fr : Active x base read mem n) (index : mem (.localSlot 13) = .bits n)
      (hash : mem (.localSlot 14) = owner .shake (material x)) : Phase x base read mem n (some 17)
  | encoded (fr : Active x base read mem n) (hash : mem (.localSlot 14) = owner .shake (material x))
      (r : mem (.localSlot 26) = ptr 14) (v : mem (.localSlot 30) = wordArray n) :
      Phase x base read mem n (some 18)
  | full (fr : Active x base read mem n)
      (hash : mem (.localSlot 14) = owner .shake (messageOf x n)) : Phase x base read mem n (some 19)
  | reset (fr : Active x base read mem n) (r : mem (.localSlot 34) = ptr 3)
      (empty : mem (.localSlot 14) = owner .shake [])
      (out : mem (.localSlot 36) = digest (result read x n)) : Phase x base read mem n (some 20)
  | appended (fr : Loop x base read mem (n+1)) (empty : mem (.localSlot 14) = owner .shake []) : Phase x base read mem n (some 21)
  | dropped (fr : Loop x base read mem (n+1)) : Phase x base read mem n (some 22)
  | done (out : mem (.localSlot 0) = .vector (vector read x x.count)) : Phase x base read mem n none

theorem live (stage : Phase x base read mem n (some j)) : j ∈ route := by
  cases stage <;> decide

def Seen (r : Next S) (j : Nat) (vs : List Datum) (ans : Reply) :=
  ∃ after, r.receipt = some ⟨after,request method j vs,ans⟩

def marked (j n : Nat) (x : Input) (read : Read) (r : Next S) : Prop :=
  match j with
  | 10 => Seen r j [] ⟨owner .shake [],[]⟩
  | 12 => Seen r j [ptr 14,view 38 37] (update .shake tag (.tuple []))
  | 16 => Seen r j [ptr 14,x.slice] (update .shake (material x) (.tuple []))
  | 18 => Seen r j [ptr 14,view 30 8] (update .shake (messageOf x n) (.tuple []))
  | 19 => Seen r j [ptr 14] (update .shake [] (digest (result read x n)))
  | _ => True

def Advanced (x : Input) (base : Heap) (read : Read) (n j : Nat) (r : Next S) :=
  r.pc = successor x n j ∧ Phase x base read r.heap (cursor n j) r.pc ∧ marked j n x read r

def movedHeap (j : Nat) (mem : Heap) := ((moves method j mem).map Prod.snd).getD mem

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFrame
