module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchPush

@[expose] public section
/-! Account for pending and committed rows throughout the query visitor. -/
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
set_option maxRecDepth 62000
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
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
variable {acc target : List Datum} {todo : List (List Datum)} {vs : List Datum}
    {step : Passage (State α T)} {path : List (Passage (State α T))}
/-- The rows still to be sampled, together with the vector in memory, determine the
    final result. A callback's row remains pending until the push is executed. -/
inductive QueryQueue (pc : Option Nat) (mem : Heap)
    (todo : List (List Datum)) (target : List Datum) : Prop
  | start : pc = some 0 → target = todo.map Datum.vector → QueryQueue pc mem todo target
  | buffer {acc : List Datum} : pc ∈ [some 2,some 3,some 4,some 5,some 15,some 17] →
      mem (.localSlot 5) = .vector acc → target = acc ++ todo.map Datum.vector →
      QueryQueue pc mem todo target
  | waiting {acc vs : List Datum} : pc = some 7 →
      mem (.localSlot 5) = .vector acc → mem (.localSlot 12) = visitorCursor →
      mem (.localSlot 15) = queryRowReply vs →
      target = acc ++ (.vector vs :: todo.map Datum.vector) → QueryQueue pc mem todo target
  | ready {acc vs : List Datum} : pc = some 10 ∨ pc = some 11 →
      mem (.localSlot 5) = .vector acc → mem (.localSlot 12) = visitorCursor →
      mem (.localSlot 14) = queryControl vs →
      target = acc ++ (.vector vs :: todo.map Datum.vector) → QueryQueue pc mem todo target
  | done {acc : List Datum} : pc = none → mem (.localSlot 0) = okValue 646 (.vector acc) →
      target = acc ++ todo.map Datum.vector → QueryQueue pc mem todo target

theorem QueryQueue.at_exit (st : QueryQueue none mem [] target) :
    mem (.localSlot 0) = okValue 646 (.vector target) := by
  cases st <;> simp_all

theorem keep_query_buffer {g : Visitor} (vector : g ≠ .rotation) (tr : Transition lib g.method j mem after)
    (std : ReadOnly lib) (site : j ∈ [2,3,15,17])
    (next : pc ∈ Visitor.edges j) (cell : mem (.localSlot 5) = .vector acc)
    (goal : target = acc ++ todo.map Datum.vector) :
    QueryQueue pc after todo target := by
  have known : Loop.Wiring.Prelude.clear [5] g.method j = true ∧
      Visitor.edges j ⊆ [some 2,some 3,some 4,some 5,some 15,some 17] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    rcases site with rfl | rfl | rfl | rfl <;> cases g <;> first | contradiction | decide +kernel
  exact .buffer (known.2 next) (((tr.kept std known.1).slot_eq List.mem_cons_self).trans cell) goal

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
