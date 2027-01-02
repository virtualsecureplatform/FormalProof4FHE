module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountSingle

@[expose] public section
/-! Check the submitted digit and extraction vector counts before batch iteration. -/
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
open Loop.Wiring.Prelude (keyPath_ok keyPrior)
variable {extra : Bool}
def outerCountPC (extra : Bool) := if extra then 24 else 20

def outerCountPath (extra : Bool) : List Nat :=
  [2,4,7,11,14,16,18] ++ if extra then [20,22] else []

def batchVector (api : Surface) (extra : Bool) (ℓ : Nat) : Addr :=
  (Parents.switching api ℓ).field (.adt (roleType api false) none) (if extra then 4 else 1)

def beforeExit : List Nat := [30,32,34,36,37,40,44,46,47,49,53,55,57,59,63,66,69,70,71,73,77,80,82,84,88,91,93,94,
   95,97,99,101,103,106,110,114,119,124,129,133,139,144,149,153,155,157,160,163,167,170,
   174,179,182,185,189,192,195,196,198,199,202,203,205,206,209,210,212,213,216,218,222]

set_option maxHeartbeats 180000000 in
theorem outer_count_path (extra : Bool) :
    let j := outerCountPC extra
    (0 :: outerCountPath extra).all (Loop.Wiring.Prelude.clear [7] 20) = true ∧
    (outerCountPath extra).all (Loop.Wiring.Prelude.clear [8] 20) = true ∧
    edgeChecks 20 (fun a b => b != j+4 || a == j+2) = true ∧
    edgeChecks 20 (fun a b => b != j+2 || a == j) = true ∧
    checksZero 20 (j+2) (j+4) (j+4) = true := by
  cases extra <;> decide +kernel

set_option maxHeartbeats 180000000 in
theorem outer_count_required :
    tracedInterval 20 28 96 beforeExit = true ∧
    tracedInterval 20 24 28 [26] = true := by decide +kernel

theorem batch_before_count (seen : Before lib 20 96 origin mem) (extra : Bool) :
    ∃ m, Before lib 20 (outerCountPC extra + 4) origin m := by
  obtain ⟨_,prior⟩ := entered_from seen outer_count_required.1 (by decide) rfl
  cases extra
  · exact entered_from prior outer_count_required.2 (by decide) rfl
  exact ⟨_,prior⟩

theorem batch_outer_length (src₀ : KeyPacket api packet mem)
    (shape : false = singleGate api.kind)
    (data : InHeaderPacket packet (batchVector api extra) (.vector rows))
    (std : PreludeMethods lib radix other)
    (step : Transition lib 20 (outerCountPC extra) mem after) :
    Loop.Word after (outerCountPC extra + 5) rows.length := by
  obtain ⟨ℓ,_,cell,ref⟩ := src₀
  have out : OuterRef (batchVector api extra ℓ) := digit_outer api ℓ
  have wire : Wired 20 (outerCountPC extra) mem [.pointer (batchVector api extra ℓ) none] [] := by
    rw [←overwrite ref]
    cases extra <;> cases api <;> first | contradiction | exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  refine length_value (radix := radix) (other := other) out (data _ _ cell) wire ?_
  cases extra
  · exact step.foreign (fn := 164) (d := 25) std rfl rfl wire
  exact step.foreign (fn := 1074) (d := 29) std rfl rfl wire

theorem batch_outer_count (start : KeyFrame false k origin)
    (packet₀ : KeyPacket api packet origin) (shape : false = singleGate api.kind)
    (data : InHeaderPacket packet (batchVector api extra) (.vector rows))
    (small : k < 2^64) (std : PreludeMethods lib radix other)
    (seen : Before lib 20 96 origin mem) : rows.length = k := by
  obtain ⟨cells,gates,test,call,zero⟩ := outer_count_path extra
  obtain ⟨_,prior⟩ := batch_before_count seen extra
  obtain ⟨_,atTest,pass⟩ := incoming_only prior (by omega) (by decide) test
  obtain ⟨_,atLen,get⟩ := incoming_only atTest (by omega) (by decide) call
  have path := atLen.walk (pcs := 0 :: outerCountPath extra) (back := keyPrior)
    keyPath_ok.1 (by decide) (by cases extra <;> rfl)
  have held := path.kept std.safe cells
  obtain ⟨ℓ,shield,cell,ref⟩ := packet₀
  have src₀ : KeyPacket api packet _ := ⟨ℓ,shield,(held.allocations ℓ).trans cell,
    (held.slot_eq List.mem_cons_self).trans ref⟩
  have len := batch_outer_length src₀ shape data std get.transition
  obtain ⟨a,header⟩ := start.batch rfl
  obtain ⟨_,first,tail⟩ := path.uncons
  have count := ((tail.kept std.safe gates).slot_eq List.mem_cons_self).trans
    (first.keyLength std header)
  have bound := get.transition.retained std.safe count (by cases extra <;> rfl)
  apply pass.equal_words (by decide) zero _ len.2 small
  rw [←overwrite bound,←len.store]
  cases extra <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
