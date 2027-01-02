module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionIssued

@[expose] public section
/-! Recover the matrix borrow, gate coordinates, per-gate vectors and submitted aggregate columns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 135000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

variable {chooseClaims : SelectClaims}

open Loop.Wiring.Prelude (okValue)
variable {claims : Datum}
variable {cut batch gateCols rawCols : List Datum} {n₁ : Nat} {aggregate : Datum}
variable {proj : ProjectionOps}
def projectionKeep (b : Bool) :=
  stackReg b 204 :: stackReg b 196 :: splitKeep b

def testArgs (b : Bool) := [222,224,225].map (stackReg b)

theorem ProjectionInput.high_view (input : ProjectionInput b k ptr gateCols rawCols mem)
    (methods : ProjectionMethods lib b ops₀ proj)
    (trn : Transition lib (stackFrame b) (stackPC b 169) mem after)
    (high : mem (.localSlot (stackReg b 196)) = .vector batch) :
    SavedSlots (projectionKeep b) mem after ∧
    after (.localSlot (stackReg b 222)) = localPointer (stackReg b 204) ∧
    after (.localSlot (stackReg b 224)) = .bits 8 ∧
    after (.localSlot (stackReg b 225)) = .bits (basisSlots b) ∧
    after (.localSlot (stackReg b 227)) = localView (stackReg b 196) batch := by
  obtain ⟨m,_,call⟩ := pure_step (d := stackReg b 227) (fn := 509) trn methods.high
    (by cases b <;> rfl)
  have z222 : m (.localSlot (stackReg b 222)) = localPointer (stackReg b 204) :=
    call.ops.set (idx := 9) (len := 2) (by cases b <;> rfl) (by intro; cases b <;> rfl)
  have z224 : m (.localSlot (stackReg b 224)) = .bits 8 := by
    refine call.ops.extract (lo := 12) (len := 1) input.width (by cases b <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases b <;> rfl
  have z225 : m (.localSlot (stackReg b 225)) = .bits (basisSlots b) := by
    refine call.ops.extract (lo := 14) (len := 1) input.slots (by cases b <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases b <;> rfl
  have ref : m (.localSlot (stackReg b 228)) = localPointer (stackReg b 196) :=
    call.ops.set (idx := 19) (len := 2) (by cases b <;> rfl) (by intro; cases b <;> rfl)
  have point := (call.ops.kept (keep := [stackReg b 196])
    (by cases b <;> rfl)).slot_eq List.mem_cons_self
  have saved := call.after_locals (keep := testArgs b) (by cases b <;> rfl)
    (by cases b <;> decide)
  exact ⟨call.kept (by cases b <;> rfl) (by cases b <;> decide),
    (saved.slot_eq (by cases b <;> decide)).trans z222,
    (saved.slot_eq (by cases b <;> decide)).trans z224,
    (saved.slot_eq (by cases b <;> decide)).trans z225,
    call.vector_slot (point.trans high) ref (by cases b <;> rfl) (by cases b <;> rfl)⟩

theorem ProjectionInput.gates_view (input : ProjectionInput b k ptr gateCols rawCols mem)
    (methods : ProjectionMethods lib b ops₀ proj)
    (trn : Transition lib (stackFrame b) (stackPC b 173) mem after)
    (view : mem (.localSlot (stackReg b 227)) = localView (stackReg b 196) batch) :
    SavedSlots (testArgs b ++ projectionKeep b) mem after ∧
    after (.localSlot (stackReg b 226)) = localView (stackReg b 196) batch ∧
    after (.localSlot (stackReg b 231)) = endView (gateField ptr) gateCols := by
  obtain ⟨m,_,call⟩ := pure_step (d := stackReg b 231) (fn := 165) trn methods.gates
    (by cases b <;> rfl)
  have vector : m (.localSlot (stackReg b 226)) = localView (stackReg b 196) batch :=
    call.ops.slice (lo := 0) (a := if b then 22488 else 55204) (b := 22418) (c := 533)
      (e := if b then 22487 else 55203) view (by cases b <;> rfl) (by cases b <;> rfl)
  have z232 : m (.localSlot (stackReg b 232)) = .pointer (gateField ptr) none := by
    refine call.ops.extract (lo := 6) (len := 2) input.proof (by cases b <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases b <;> rfl
  have ref := (call.moved 0 (stackReg b 232) (by cases b <;> rfl)).trans (congrArg some z232)
  have saved := call.after_locals (keep := [stackReg b 226])
    (by cases b <;> rfl) (by cases b <;> decide)
  exact ⟨call.kept (by cases b <;> rfl) (by cases b <;> decide),
    (saved.slot_eq List.mem_cons_self).trans vector,
    call.outer_view ref input.tables (by cases b <;> rfl)⟩

theorem ProjectionInput.columns_view (input : ProjectionInput b k ptr gateCols rawCols mem)
    (methods : ProjectionMethods lib b ops₀ proj)
    (trn : Transition lib (stackFrame b) (stackPC b 176) mem after)
    (view : mem (.localSlot (stackReg b 231)) = endView (gateField ptr) gateCols) :
    SavedSlots (stackReg b 226 :: (testArgs b ++ projectionKeep b)) mem after ∧
    after (.localSlot (stackReg b 230)) = endView (gateField ptr) gateCols ∧
    after (.localSlot (stackReg b 235)) = endView (aggregateField ptr) rawCols := by
  obtain ⟨m,_,call⟩ := pure_step (d := stackReg b 235) (fn := 178) trn methods.columns
    (by cases b <;> rfl)
  have vector : m (.localSlot (stackReg b 230)) = endView (gateField ptr) gateCols :=
    call.ops.slice (lo := 0) (a := if b then 22493 else 22491) (b := 11062) (c := 533)
      (e := if b then 22492 else 55208) view (by cases b <;> rfl) (by cases b <;> rfl)
  have z236 : m (.localSlot (stackReg b 236)) = .pointer (aggregateField ptr) none := by
    refine call.ops.extract (lo := 6) (len := 2) input.proof (by cases b <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases b <;> rfl
  have ref := (call.moved 0 (stackReg b 236) (by cases b <;> rfl)).trans (congrArg some z236)
  have saved := call.after_locals (keep := [stackReg b 230])
    (by cases b <;> rfl) (by cases b <;> decide)
  exact ⟨call.kept (by cases b <;> rfl) (by cases b <;> decide),
    (saved.slot_eq List.mem_cons_self).trans vector,
    call.outer_view ref input.columns (by cases b <;> rfl)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
