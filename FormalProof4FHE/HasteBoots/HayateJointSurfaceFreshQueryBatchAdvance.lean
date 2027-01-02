module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchQueue

@[expose] public section
/-! Advance the collection invariant through each non-callback instruction. -/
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
theorem QueryQueue.non_callback {g : Visitor} (methods : RowMethods machine g)
    (std : ReadOnly machine)
    (valid : step.Valid (handler machine fuel depth) machine.cleanup g.method)
    (returns : step.next = none → passed g.method step.after)
    (non : step.number ≠ 4)
    (st : QueryQueue (some step.number) step.mem todo target) :
    QueryQueue step.next step.after todo target := by
  have next := Visitor.edge (g := g) valid returns
  have tr : Transition machine g.method step.number step.mem step.after := ⟨_,_,_,valid,rfl,rfl,rfl⟩
  cases st with
  | start eq goal =>
    rw [Option.some.inj eq] at tr next
    exact .buffer (by rw [List.mem_singleton.mp next]; decide) (methods.empty_queries tr) goal
  | buffer here cell goal =>
    have site : step.number ∈ [2,3,4,5,15,17] := by simpa using here
    by_cases pack : step.number = 5
    · rw [pack] at tr next
      exact .done (List.mem_singleton.mp next) (query_pack (g := g) methods.vector tr cell) goal
    exact keep_query_buffer (g := g) methods.vector tr std (by simpa [non,pack] using site) next cell goal
  | waiting eq cell ptr reply goal =>
    rw [Option.some.inj eq] at tr next
    obtain ⟨kept,result⟩ := query_branch (g := g) methods.vector tr std reply
    exact .ready (.inl (List.mem_singleton.mp next)) ((kept.slot_eq (by decide)).trans cell)
      ((kept.slot_eq (by decide)).trans ptr) result goal
  | ready here cell ptr control goal =>
    rcases here with eq | eq
    · have advance := query_continues (g := g) methods.vector valid (Option.some.inj eq) control
      rw [Option.some.inj eq] at tr
      have kept := tr.kept std (keep := [5,12,14]) (by
        have vector := methods.vector
        cases g <;> first | contradiction | decide +kernel)
      exact .ready (.inr advance) ((kept.slot_eq (by decide)).trans cell)
        ((kept.slot_eq (by decide)).trans ptr) ((kept.slot_eq (by decide)).trans control) goal
    rw [Option.some.inj eq] at tr next
    exact .buffer (by rw [List.mem_singleton.mp next]; decide) (methods.push_query tr cell ptr control)
      (by simpa using goal)
  | done eq => contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
