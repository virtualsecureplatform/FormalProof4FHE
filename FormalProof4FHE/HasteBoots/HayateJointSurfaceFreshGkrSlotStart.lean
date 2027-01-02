module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSharedRoute

@[expose] public section
/-! Track the exact size of stacked_virtual_slot_commitments alongside its range iterator. -/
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

open Loop.StdLib (range)
variable {count₀ : Nat}

theorem no_rejections (lib : Imports S) (top : i < count) :
    Rejections lib i [] := by
  refine ⟨top,?_⟩
  intro post pc mem x y _ _ hit
  cases pc <;> contradiction

structure SlotBuilder (n j : Nat) (m : Heap) : Prop where
  range₀ : m (.localSlot 8) = range j n
  wrote : ∃ rows, m (.localSlot 3) = .vector rows ∧ rows.length = j

theorem VectorMethods.started (service : VectorMethods lib)
    (arg : origin (.localSlot 2) = .bits n) (walk : Walk lib 62 [0,2,4] origin mem) :
    SlotBuilder n 0 mem := by
  obtain ⟨m,first,tail⟩ := walk.uncons
  obtain ⟨t,second,last⟩ := tail.uncons
  have loaded := (iter_stable first service.iter.clean service.iter.reserve rfl rfl).trans arg
  have args : Wired 62 2 m [range 0 n] [] := by
    rw [←overwrite loaded]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have result : t (.localSlot 5) = range 0 n :=
    service.iter.range.uniform second (k := 157) rfl args (fun _ => rfl)
  obtain ⟨_,_,call⟩ := pure_step (d := 3) (fn := 1703) first service.empty rfl
  have out : m (.localSlot 3) = .vector [] := call.stored.trans (Option.some.inj call.answer).symm
  have save := stable_walk (keep := [3]) tail service.iter.clean
    (fun j h => service.stable j (List.all_eq_true.mp
      (show [2,4].all vectorPass = true by decide +kernel) _ h)) (by decide +kernel)
  refine ⟨?_,[],(save.slot_eq List.mem_cons_self).trans out,rfl⟩
  rw [←iter_result last.single rfl,←overwrite result]
  rfl

theorem SlotBuilder.read (st : SlotBuilder n j mem) (service : VectorMethods lib)
    (trn : Transition lib 62 7 mem after) :
    (after (.localSlot 9) = (DigestIter.slots.nextReply (.root (.localSlot 0)) j n).value) ∧
    after (.localSlot 3) = mem (.localSlot 3) ∧
    (j < n → after (.localSlot 8) = range (j+1) n) := by
  obtain ⟨m,out,wrote,eq⟩ := service.iter.writes (it := .slots) (addr := .root (.localSlot 0))
    (j := j) (n := n) trn st.range₀
  have same := unchanged_import trn service.iter.clean (service.stable _ rfl) rfl
  refine ⟨?_,same.slot_eq List.mem_cons_self,?_⟩
  · rw [eq]
    exact root_eq ..
  intro next
  rw [DigestIter.nextReply,ite_eq_left next] at wrote eq
  have written : replace m (.localSlot 8) (range (j+1) n) = out := Option.some.inj wrote
  rw [eq,←written]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
