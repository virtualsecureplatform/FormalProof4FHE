module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLeafSources

@[expose] public section
/-! Trace request, form, ticket, claim and projected-source borrows at the terminal call. -/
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

def compareKeep := 268::286::leafKeep

theorem LeafInput.coin_view (input : LeafInput g rows coins trials pt cur mem)
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (trn : Transition lib (algebraFor ver) 207 mem after)
    (table : mem (.localSlot 5) = endView ptr rows) :
    SavedSlots compareKeep mem after ∧
      after (.localSlot 302) = localView 8 g.rows ∧ after (.localSlot 303) = endView ptr rows ∧
      after (.localSlot 305) = localView 128 coins := by
  obtain ⟨m,_,call⟩ := pure_step (d := 305) (fn := 1376) trn methods.coins
    (by cases ver <;> rfl)
  have a : m (.localSlot 302) = localView 8 g.rows :=
    call.ops.slice (lo := 6) (a := 46663) (b := 19642) (c := 533) (e := 47162)
      input.ready.requests (by cases ver <;> rfl) (by cases ver <;> rfl)
  have b : m (.localSlot 303) = endView ptr rows :=
    call.ops.slice (lo := 8) (a := 29058) (b := 19653) (c := 533) (e := 47163)
      table (by cases ver <;> rfl) (by cases ver <;> rfl)
  have ref : m (.localSlot 306) = localPointer 128 :=
    call.ops.set (idx := 13) (len := 2) (by cases ver <;> rfl) (by intro; cases ver <;> rfl)
  have coins₀ := (call.ops.kept (keep := [128]) (by cases ver <;> rfl)).slot_eq List.mem_cons_self
  have save := call.after_locals (keep := [302,303]) (by cases ver <;> rfl) (by decide)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),
    (save.slot_eq (by decide)).trans a,(save.slot_eq (by decide)).trans b,
    call.vector_slot (coins₀.trans input.tickets) ref (by cases ver <;> rfl) (by cases ver <;> rfl)⟩

theorem leaf_claims
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (trn : Transition lib (algebraFor ver) 213 mem after)
    (view : mem (.localSlot 305) = localView 128 coins)
    (vals : mem (.localSlot 210) = .vector cur) :
    SavedSlots (302::303::compareKeep) mem after ∧
      after (.localSlot 304) = localView 128 coins ∧
      after (.localSlot 309) = localView 210 cur := by
  obtain ⟨m,_,call⟩ := pure_step (d := 309) (fn := 509) trn methods.claims
    (by cases ver <;> rfl)
  have a : m (.localSlot 304) = localView 128 coins :=
    call.ops.slice (lo := 0) (a := 47170) (b := 47167) (c := 533) (e := 47169)
      view (by cases ver <;> rfl) (by cases ver <;> rfl)
  have ref : m (.localSlot 310) = localPointer 210 :=
    call.ops.set (idx := 6) (len := 2) (by cases ver <;> rfl) (by intro; cases ver <;> rfl)
  have live := (call.ops.kept (keep := [210]) (by cases ver <;> rfl)).slot_eq List.mem_cons_self
  have save := call.after_locals (keep := [304]) (by cases ver <;> rfl) (by decide)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),(save.slot_eq (by decide)).trans a,
    call.vector_slot (live.trans vals) ref (by cases ver <;> rfl) (by cases ver <;> rfl)⟩

theorem leaf_projected
    (methods : LeafMethods lib (algebraFor ver) ops₀)
    (trn : Transition lib (algebraFor ver) 217 mem after)
    (view : mem (.localSlot 309) = localView 210 cur)
    (vals : mem (.localSlot 286) = .vector scs) :
    SavedSlots (302::303::304::compareKeep) mem after ∧
      after (.localSlot 308) = localView 210 cur ∧
      after (.localSlot 313) = localView 286 scs := by
  obtain ⟨m,_,call⟩ := pure_step (d := 313) (fn := 509) trn methods.projected
    (by cases ver <;> rfl)
  have a : m (.localSlot 308) = localView 210 cur :=
    call.ops.slice (lo := 0) (a := 31472) (b := 22418) (c := 533) (e := 31471)
      view (by cases ver <;> rfl) (by cases ver <;> rfl)
  have ref : m (.localSlot 314) = localPointer 286 :=
    call.ops.set (idx := 6) (len := 2) (by cases ver <;> rfl) (by intro; cases ver <;> rfl)
  have live := (call.ops.kept (keep := [286]) (by cases ver <;> rfl)).slot_eq List.mem_cons_self
  have save := call.after_locals (keep := [308]) (by cases ver <;> rfl) (by decide)
  exact ⟨call.kept (by cases ver <;> rfl) (by decide),(save.slot_eq (by decide)).trans a,
    call.vector_slot (live.trans vals) ref (by cases ver <;> rfl) (by cases ver <;> rfl)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
