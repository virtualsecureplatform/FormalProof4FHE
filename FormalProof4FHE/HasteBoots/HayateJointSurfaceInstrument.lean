module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSilent

@[expose] public section
/-! Instrument imported calls with ordinary query addresses, the returned transcript tokens and opening arguments. The updated log is invisible to all operational code. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
open Filter HayateRustUllbc
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcResult (Payload)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed.Adaptive (Program thenSome)
open HayateWide (Reads)

namespace MachineCode
namespace Erasure

variable {S T X : Type} {f : T → S} {h : Handler S} {g : Handler T}
    {lib : Imports S} {aux : Imports T} {depth fuel i j : ℕ} {x : T} {y : S}
    {mem : Heap} {xs : List Datum} {ans : Reply} {exit : End} {inv : Invocation}
    {req : Request} {pc : Option Nat} {raw : BasicBlock} {dispose : Dispose}
open HayateFlow (Cursor)
open HayateRustCalls (Call)
open Wire (Bytes)
open ByteOracle.Xof.Deferred.Packed.Adaptive (Program)
open MachineCode.Queries (Implements Delivers delivers)
open InputIndexedOracle (World)
variable {α : Type} {L : ℕ} {w : World}

abbrev Base (S : Type) := Cursor × S
open HayateRustTokens (Token)

/-- Save the operations before each opening as well as any trailing
operations. This tape is private to the instrumented execution. -/
structure Tape where
  closed : List (List Token)
  pending : List Token

def Tape.empty : Tape := ⟨[],[]⟩

def Tape.issue (tape : Tape) (ts : List Token) : Tape :=
  ⟨tape.closed,tape.pending ++ ts⟩

def Tape.enter (tape : Tape) : Tape := ⟨tape.closed ++ [tape.pending],[]⟩

structure Book (α : Type) where
  queries : CallLog α
  tape : Tape

def Book.empty : Book α := ⟨CallLog.empty,Tape.empty⟩

abbrev State (α S : Type) := Cursor × S × Book α

def project (s : State α S) : Base S := (s.1,s.2.1)
def watch (s : State α S) := s.2.2.queries
def written (s : State α S) := s.2.2.tape
def counter (s : State α S) := (watch s).charge

def decorate (s : Base S) (log : Book α) : State α S := (s.1,s.2,log)

inductive Note (α : Type)
  | ordinary (inputs : List Bytes) (tokens : List Token)
  | opening (call : Call α)

def Note.update (log : Book α) (cursor : Cursor) : Note α → Book α
  | .ordinary inputs ts => ⟨log.queries.issue inputs,log.tape.issue ts⟩
  | .opening call => ⟨log.queries.enter (argumentsAt call cursor),log.tape.enter⟩

def Note.cost : Note α → ℕ
  | .ordinary inputs _ => inputs.length
  | .opening _ => 2^30

def after (s : State α S) (y : Base S) (tag : Note α) : State α S :=
  decorate y (tag.update s.2.2 s.1)

theorem counted (s : State α S) (y : Base S) (tag : Note α) :
    counter (after s y tag) = counter s + tag.cost := by
  cases tag with
  | ordinary xs ts => exact CallLog.issue_charge (watch s) xs
  | opening c => exact CallLog.enter_charge (watch s) (argumentsAt c s.1)

/-- An annotation may inspect the evaluated operands and reply.
It cannot modify either the request, reply or operational state. -/
abbrev Annotation (α S : Type) :=
  Nat → Nat → Base S → Heap → Request → Reply → Base S → Note α

def instrument (lib : Imports (Base S)) (note : Annotation α S) : Imports (State α S) where
  payload := lib.payload
  cleanup := lib.cleanup
  foreign i j s mem req :=
    (lib.foreign i j (project s) mem req).map fun r =>
      (r.1,after s r.2 (note i j (project s) mem req r.1 r.2))

theorem silent (lib : Imports (Base S)) (note : Annotation α S) :
    Silent project (instrument lib note) lib := by
  refine ⟨rfl,rfl,?_⟩
  intro i j s mem req
  simp only [instrument]
  cases lib.foreign i j (project s) mem req <;> rfl

theorem preserves (lib : Imports (Base S)) (note : Annotation α S)
    (s y : Base S) (log : Book α) :
    children lib fuel depth i s mem xs = some (ans,y) ↔
      ∃ out : Book α, children (instrument lib note) fuel depth i (decorate s log) mem xs =
        some (ans,decorate y out) := by
  have ok := silent lib note
  constructor
  · intro run
    obtain ⟨⟨cur,rest,out⟩,full,rfl⟩ :=
      (ok.success (x := decorate s log) (y := y) (ans := ans) (i := i)
        (fuel := fuel) (depth := depth) (mem := mem) (xs := xs)).mp run
    exact ⟨out,full⟩
  rintro ⟨out,h⟩
  exact (ok.success (x := decorate s log)).mpr ⟨decorate y out,h,rfl⟩

end Erasure

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
