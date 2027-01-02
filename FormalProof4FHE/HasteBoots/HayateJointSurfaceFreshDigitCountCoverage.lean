module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountBody

@[expose] public section
/-! Induct over actual batch execution and accumulate all successful row tests. -/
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
open Loop.Wiring.Scratch (keyMore keyMore_ok)
variable {P : Nat → Prop} {z : Nat}
def GatePrefix (P : Nat → Prop) (n : Nat) := ∀ h, h < n → P h

theorem GatePrefix.next (seen : GatePrefix P n) (hit : P n) : GatePrefix P (n+1) := by
  intro i lt
  by_cases same : i = n
  · exact same.symm ▸ hit
  exact seen i (by omega)

def GateChecks (P : Nat → Prop) (k : Nat) (mem : Heap) : CountPhase → Prop
  | .outside => True
  | .seed => mem (.localSlot 97) = Loop.StdLib.range 0 k
  | .ready => ∃ n, GatePrefix P n ∧ mem (.localSlot 100) = Loop.StdLib.range n k
  | .test => ∃ n, GatePrefix P n ∧ BatchAdvance n k mem
  | .finish => GatePrefix P k
  | .item => ∃ n, GatePrefix P n ∧ mem (.localSlot 101) = .data 169 (some 1) [.bits n] ∧
      mem (.localSlot 100) = Loop.StdLib.range (n+1) k
  | .check => ∃ n, GatePrefix P n ∧ mem (.localSlot 105) = .bits n ∧
      mem (.localSlot 100) = Loop.StdLib.range (n+1) k

theorem CountMethods.checked_all (methods : CountMethods lib)
    (start : ∀ m, Before lib 20 91 origin m → m (.localSlot 8) = .bits k)
    (gate : ∀ n m m', Before lib 20 157 origin m → m (.localSlot 105) = .bits n →
      OnEdge lib 20 157 160 m m' → P n)
    (exit : Before lib 20 96 origin mem) : GatePrefix P k := by
  apply frame_invariant (P := fun j m => GateChecks P k m (countPhase j)) exit True.intro
  intro j t m m' prior edge state
  have hop := edge.count_hop methods
  have legal := of_decide_eq_true (edge.allowed (by decide) gate_loop_cert.1)
  rcases legal with off | link | ⟨a,b,h⟩ | ⟨a,b,h⟩
  · rw [off]
    trivial
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at link
    rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (hop.transfer.store (d := 97) (fn := 157) (v := Loop.StdLib.range 0 k)
        rfl rfl (Loop.Wiring.keyBatch_init (start _ prior)) rfl (by decide)).2
    · exact ⟨0,fun _ => nofun,(hop.start_key (n := k) state).2⟩
    · obtain ⟨n,done,live⟩ := state
      exact ⟨n,done,methods.next_gate edge live⟩
    · obtain ⟨n,done,choice⟩ := state
      exact fun i lt => done i (lt.trans_le (choice.exit edge))
    · obtain ⟨n,done,choice⟩ := state
      exact ⟨n,done,choice.enter methods edge⟩
    · obtain ⟨n,done,row,range⟩ := state
      obtain ⟨saved,idx⟩ := hop.key_counter row
      exact ⟨n,done,idx,(saved.slot_eq List.mem_cons_self).trans range⟩
    obtain ⟨n,done,idx,range⟩ := state
    have held := hop.guarded keyMore_ok (by decide)
    exact ⟨n+1,done.next (gate _ _ _ prior idx edge),(held.slot_eq List.mem_cons_self).trans range⟩
  · rw [a] at state
    rw [b]
    obtain ⟨n,done,idx,range⟩ := state
    have saved := methods.gate_locals edge h
    exact ⟨n,done,(saved.slot_eq (by decide)).trans idx,(saved.slot_eq (by decide)).trans range⟩
  rw [a] at state
  rw [b]
  obtain ⟨n,done,range⟩ := state
  have saved := hop.guarded keyMore_ok h
  exact ⟨n,done,(saved.slot_eq List.mem_cons_self).trans range⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
