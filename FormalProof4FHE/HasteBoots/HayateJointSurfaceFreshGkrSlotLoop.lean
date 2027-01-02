module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSlotStart

@[expose] public section
/-! Relate every successful iterator step to exactly one appended slot commitment. -/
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

def slotLoop := [10,12,14,16,17,18,19,20,21,22]
def slotAppend := [10,12,14,16,17,18]

theorem VectorMethods.across (service : VectorMethods lib)
    (walk : Walk lib 62 slotLoop mem after) (vec : mem (.localSlot 3) = .vector rows) :
    after (.localSlot 8) = mem (.localSlot 8) ∧
    ∃ v, after (.localSlot 3) = .vector (rows ++ [v]) := by
  have save := stable_walk (keep := [8]) walk service.iter.clean
    (fun j h => service.iter.active .slots _ (List.all_eq_true.mp
      (show slotLoop.all DigestIter.slots.active = true by decide +kernel) _ h)) (by decide +kernel)
  refine ⟨save.slot_eq List.mem_cons_self,?_⟩
  obtain ⟨_,body,tail⟩ := walk.split (pre := slotAppend) (rest := [19,20,21,22])
  have same := stable_walk (keep := [3]) body service.iter.clean
    (fun j h => service.stable j (List.all_eq_true.mp
      (show slotAppend.all vectorPass = true by decide +kernel) _ h)) (by decide +kernel)
  obtain ⟨_,loan,tail⟩ := tail.uncons
  obtain ⟨_,write,finish⟩ := tail.uncons
  have bind := service.loan loan
  obtain ⟨v,added⟩ := service.extended write
    (bind.1.trans ((same.slot_eq List.mem_cons_self).trans vec)) bind.2
  have stable := stable_walk (keep := [3]) finish service.iter.clean
    (fun j h => service.stable j (List.all_eq_true.mp
      (show [21,22].all vectorPass = true by decide +kernel) _ h)) (by decide +kernel)
  exact ⟨v,(stable.slot_eq List.mem_cons_self).trans added⟩

theorem SlotBuilder.branch (st : SlotBuilder n j mem) (service : VectorMethods lib)
    (run : AcceptsFrom lib 62 post 7 mem) :
    ∃ t, AcceptsFrom lib 62 post (if j < n then 10 else 9) t ∧
      t (.localSlot 3) = mem (.localSlot 3) ∧ (j < n → t (.localSlot 8) = range (j+1) n) := by
  have rej := no_rejections lib (i := 62) (by decide)
  obtain ⟨mid,first,next⟩ := rej.edge (k := 8) run (by decide +kernel)
  obtain ⟨k,_,t,edge,tail⟩ := rej.next (pcs := [9,10,11]) next (by decide +kernel)
  obtain ⟨option,vec,range₀⟩ := st.read service first.transition
  have gate : (plainStep lib.cleanup 62 8 mid).map Prod.fst =
      some (some (if j < n then 10 else 9)) := by
    rw [←overwrite option,DigestIter.nextReply]
    split <;> rfl
  rw [edge.plain rfl,Option.map_some,Option.some.injEq,Option.some.injEq] at gate
  have held := quiet_saved (keep := [3,8]) edge.transition service.iter.clean rfl rfl
  exact ⟨t,gate ▸ tail,(held.slot_eq (by decide)).trans vec,
    fun h => (held.slot_eq (by decide)).trans (range₀ h)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
