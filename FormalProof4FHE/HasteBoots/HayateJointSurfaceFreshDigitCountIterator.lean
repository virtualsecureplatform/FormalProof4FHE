module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountRow

@[expose] public section
/-! The translated range can signal exhaustion only after visiting all gate indices. -/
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
open Loop.Wiring (keyBatch_next)
open HayateRustUllbcStore (root_eq)

/-- Distinguish exhaustion from a live item with its actual numeric payload. -/
def BatchAdvance (n k : Nat) (mem : Heap) :=
  (k ≤ n ∧ mem (.localSlot 101) = .data 169 (some 0) []) ∨
  (n < k ∧ mem (.localSlot 101) = .data 169 (some 1) [.bits n] ∧
    mem (.localSlot 100) = Loop.StdLib.range (n+1) k)

theorem CountMethods.next_gate (methods : CountMethods lib)
    (edge : OnEdge lib 20 94 95 mem after)
    (range : mem (.localSlot 100) = Loop.StdLib.range n k) :
    BatchAdvance n k after := by
  have hop := edge.count_hop methods
  have choice := (hop.increment (it := 100) (opt := 101) (keep := keyFixed)
    rfl rfl keyBatch_next range (by decide) (by decide) (by decide)).2
  obtain ⟨r,out,invoke,writes,placed⟩ := hop.transfer.reply (d := 101) (fn := 158) rfl rfl keyBatch_next
  have read : (Addr.root (.localSlot 100)).load (taken keyBatch.id 94 mem) =
      some (Loop.StdLib.range n k) := by
    rw [Addr.load,keyBatch_next.saved.slot_eq List.mem_cons_self,range]
    rfl
  change Loop.StdLib.advance (taken keyBatch.id 94 mem) [.pointer (.root (.localSlot 100)) none] =
    some r at invoke
  simp only [Loop.StdLib.advance,read,Loop.StdLib.range,Option.bind_eq_bind,
    Option.bind_some,pure,Option.some.injEq] at invoke
  subst r
  have eq : after (.localSlot 101) = (Loop.StdLib.next n k).value := by
    rw [placed,root_eq]
  by_cases active : n < k
  · rw [Loop.StdLib.next,ite_eq_left active] at eq
    rcases choice with empty | more
    · rw [empty] at eq
      cases eq
    exact .inr ⟨active,more⟩
  rw [Loop.StdLib.next,ite_eq_right active] at eq
  exact .inl ⟨Nat.le_of_not_lt active,eq⟩

theorem BatchAdvance.exit (state : BatchAdvance n k mem)
    (edge : OnEdge lib 20 95 96 mem after) : k ≤ n := by
  rcases state with end₀ | ⟨_,row,_⟩
  · exact end₀.1
  have result : (plainStep lib.cleanup 20 95 mem).map Prod.fst = some (some 97) := by
    rw [←overwrite row]
    rfl
  rw [edge.plain rfl,Option.map_some,Option.some.injEq,Option.some.injEq] at result
  contradiction

theorem BatchAdvance.enter (state : BatchAdvance n k mem)
    (methods : CountMethods lib) (edge : OnEdge lib 20 95 97 mem after) :
    after (.localSlot 101) = .data 169 (some 1) [.bits n] ∧
      after (.localSlot 100) = Loop.StdLib.range (n+1) k := by
  apply ((edge.count_hop methods).continue_key (k := n) (n := k) ?_).2
  exact state.imp And.right And.right

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
