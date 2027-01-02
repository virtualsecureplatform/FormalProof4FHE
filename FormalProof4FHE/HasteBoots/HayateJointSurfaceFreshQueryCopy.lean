module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryInstall

@[expose] public section
/-! Move both successful query results through Result::branch and preserve the vectors during the digit append. -/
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
theorem QueryMethods.direct_copy (methods : QueryMethods machine compute)
    (steps : Walk machine 19 (queryTransfers true) origin mem)
    (ret : origin (.localSlot 120) = okValue 592 (.vector vals)) :
    mem (.localSlot 118) = .vector vals := by
  obtain ⟨m₁,branch,rest⟩ := steps.uncons
  obtain ⟨m₂,tag,rest⟩ := rest.uncons
  obtain ⟨m₃,move,last⟩ := rest.uncons
  have result : m₁ (.localSlot 119) = okValue 591 (.vector vals) := by
    apply branch.observed
    intro _ _ _
    rw [←overwrite ret]
    rfl
  have held := (quiet_saved (keep := [119]) tag methods.known.point.drop
    (by decide +kernel) (by decide +kernel)).slot_eq List.mem_cons_self
  have copied : m₃ (.localSlot 118) = .vector vals := by
    apply move.observed
    intro _ _ _
    rw [←overwrite (held.trans result)]
    rfl
  have keep := ((digit_write_unit methods.direct).saved (d := 129) (fn := 756) (keep := [118])
    last.single rfl (by decide +kernel) (by decide)).1
  exact (keep.slot_eq List.mem_cons_self).trans copied

theorem QueryMethods.batch_copy (methods : QueryMethods machine compute)
    (steps : Walk machine 20 (queryTransfers false) origin mem)
    (ret : origin (.localSlot 238) = okValue 646 (.vector vals)) :
    mem (.localSlot 236) = .vector vals := by
  obtain ⟨m₁,branch,rest⟩ := steps.uncons
  obtain ⟨m₂,tag,rest⟩ := rest.uncons
  obtain ⟨m₃,move,last⟩ := rest.uncons
  have result : m₁ (.localSlot 237) = okValue 645 (.vector vals) := by
    apply branch.observed
    intro _ _ _
    rw [←overwrite ret]
    rfl
  have held := (quiet_saved (keep := [237]) tag methods.known.point.drop
    (by decide +kernel) (by decide +kernel)).slot_eq List.mem_cons_self
  have copied : m₃ (.localSlot 236) = .vector vals := by
    apply move.observed
    intro _ _ _
    rw [←overwrite (held.trans result)]
    rfl
  have keep := ((digit_write_unit methods.batch).saved (d := 250) (fn := 520) (keep := [236])
    last.single rfl (by decide +kernel) (by decide)).1
  exact (keep.slot_eq List.mem_cons_self).trans copied

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
