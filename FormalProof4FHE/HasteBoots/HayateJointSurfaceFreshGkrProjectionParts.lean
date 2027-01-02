module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionSplit

@[expose] public section
/-! Check both parts of the split and the exact base depth supplied to the second scalar query. -/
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
def projectedParts (b : Bool) := [195,196,208,209].map (stackReg b)

theorem ProjectionInput.parts (input : ProjectionInput b k ptr gateCols rawCols mem)
    (methods : ProjectionMethods lib b ops₀ proj)
    (trn : Transition lib (stackFrame b) (stackPC b 148) mem after)
    (pair : mem (.localSlot (stackReg b 197)) = splitAnswer cut batch) :
    SavedSlots (splitKeep b) mem after ∧
    after (.localSlot (stackReg b 195)) = .vector cut ∧
    after (.localSlot (stackReg b 196)) = .vector batch ∧
    after (.localSlot (stackReg b 208)) = .bits (baseDepth b .batch) ∧
    after (.localSlot (stackReg b 209)) = .bits 8 ∧
    after (.localSlot (stackReg b 211)) = localView (stackReg b 195) cut := by
  obtain ⟨m,_,call⟩ := pure_step (d := stackReg b 211) (fn := 509) trn methods.low
    (by cases b <;> rfl)
  have z195 : m (.localSlot (stackReg b 195)) = .vector cut := by
    refine call.ops.extract (lo := 4) (len := 1) pair (by cases b <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases b <;> rfl
  have z196 : m (.localSlot (stackReg b 196)) = .vector batch := by
    refine call.ops.extract (lo := 4) (len := 3) pair (by cases b <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases b <;> rfl
  have z208 : m (.localSlot (stackReg b 208)) = .bits (baseDepth b .batch) := by
    refine call.ops.extract (lo := 15) (len := 1) input.depth (by cases b <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases b <;> rfl
  have z209 : m (.localSlot (stackReg b 209)) = .bits 8 := by
    refine call.ops.extract (lo := 17) (len := 1) input.width (by cases b <;> rfl) ?_
    intro t h
    rw [←overwrite h]
    cases b <;> rfl
  have ref : m (.localSlot (stackReg b 212)) = localPointer (stackReg b 195) :=
    call.ops.set (idx := 22) (len := 2) (by cases b <;> rfl) (by intro; cases b <;> rfl)
  have saved := call.after_locals (keep := projectedParts b) (by cases b <;> rfl)
    (by cases b <;> decide)
  exact ⟨call.kept (by cases b <;> rfl) (by cases b <;> decide),
    (saved.slot_eq (by cases b <;> decide)).trans z195,
    (saved.slot_eq (by cases b <;> decide)).trans z196,
    (saved.slot_eq (by cases b <;> decide)).trans z208,
    (saved.slot_eq (by cases b <;> decide)).trans z209,
    call.vector_slot z195 ref (by cases b <;> rfl) (by cases b <;> rfl)⟩

theorem ProjectionMethods.query (methods : ProjectionMethods lib b ops₀ proj)
    (trn : Transition lib (stackFrame b) (stackPC b 152) mem after)
    (point : mem (.localSlot (stackReg b 195)) = .vector cut)
    (depth : mem (.localSlot (stackReg b 208)) = .bits (baseDepth b .batch))
    (width : mem (.localSlot (stackReg b 209)) = .bits 8)
    (view : mem (.localSlot (stackReg b 211)) = localView (stackReg b 195) cut) :
    SavedSlots (stackReg b 196 :: splitKeep b) mem after ∧
    ∃ result, ops₀.scalar (baseDepth b .batch) cut = some result ∧
      after (.localSlot (stackReg b 207)) = leafReply 371 LeafQuery.encode result := by
  obtain ⟨m,e,call⟩ := pure_step (d := stackReg b 207) (fn := 513) trn methods.scalar
    (by cases b <;> rfl)
  have vector : m (.localSlot (stackReg b 210)) = localView (stackReg b 195) cut :=
    call.ops.slice (lo := 0) (a := if b then 22468 else 55199) (b := 22418) (c := 533)
      (e := if b then 22467 else 55198) view (by cases b <;> rfl) (by cases b <;> rfl)
  have saved := call.ops.kept (keep := [stackReg b 208,stackReg b 209]) (by cases b <;> rfl)
  have kept := call.saved [stackReg b 195] (by cases b <;> rfl)
  have read := local_vector_view ((kept.slot_eq List.mem_cons_self).trans point)
  have a := (call.moved 0 (stackReg b 208) (by cases b <;> rfl)).trans
    (congrArg some ((saved.slot_eq (by simp)).trans depth))
  have c := (call.moved 1 (stackReg b 209) (by cases b <;> rfl)).trans
    (congrArg some ((saved.slot_eq (by simp)).trans width))
  have d := (call.moved 2 (stackReg b 210) (by cases b <;> rfl)).trans (congrArg some vector)
  have result := call.answer
  simp only [LeafOperations.query,a,c,d,Option.bind_eq_bind,Option.bind_some,read] at result
  obtain ⟨out,ran,eq⟩ := Option.bind_eq_some_iff.mp result
  exact ⟨call.kept (by cases b <;> rfl) (by cases b <;> decide),out,ran,
    call.stored.trans (Option.some.inj eq).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
