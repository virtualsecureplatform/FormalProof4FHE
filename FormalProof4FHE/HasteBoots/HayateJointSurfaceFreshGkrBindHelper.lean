module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrBindStart

@[expose] public section
/-! Read actual helper fields at all three geometry checks and discharge the depth comparison. -/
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

theorem BindGeometry.read_depth (calls : BindGeometry lib ver)
    (view : HelperAt ver 3 n ℓ ptr mem)
    (step : Transition lib (bindFor ver) 64 mem after) :
    SavedSlots bindKeep mem after ∧ after (.localSlot 62) = .bits n := by
  have wire : Wired (bindFor ver) 64 mem [.pointer ptr none] bindKeep := by
    rw [←overwrite view.arg]
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  apply calls.depth.wired (fn := if bindFor ver = 87 then 109 else 1721) step
    (by cases ver <;> decide +kernel) wire (by decide)
  intro m saved
  exact (view.held (row_kept saved) (by decide)).depth

theorem BindGeometry.read_lanes (calls : BindGeometry lib ver)
    (view : HelperAt ver 3 n ℓ ptr mem)
    (step : Transition lib (bindFor ver) 71 mem after) :
    SavedSlots bindKeep mem after ∧ after (.localSlot 66) = .bits 8 := by
  have wire : Wired (bindFor ver) 71 mem [.pointer ptr none] bindKeep := by
    rw [←overwrite view.arg]
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  apply calls.lanes.wired (fn := if bindFor ver = 87 then 77 else 3135) step
    (by cases ver <;> decide +kernel) wire (by decide)
  intro m saved
  exact (view.held (row_kept saved) (by decide)).width

theorem BindGeometry.read_fallback (calls : BindGeometry lib ver)
    (view : HelperAt ver 3 n ℓ ptr mem)
    (step : Transition lib (bindFor ver) 74 mem after) :
    SavedSlots bindKeep mem after ∧ after (.localSlot 70) = .bits 8 := by
  have wire : Wired (bindFor ver) 74 mem [.pointer ptr none] bindKeep := by
    rw [←overwrite view.arg]
    cases ver <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  apply calls.fallback.wired (fn := if bindFor ver = 87 then 77 else 3135) step
    (by cases ver <;> decide +kernel) wire (by decide)
  intro m saved
  exact (view.held (row_kept saved) (by decide)).width

theorem BindState.read_depth (st : BindState ver n ℓ ptr num width mem)
    (calls : BindGeometry lib ver) (small : n < 64) (degree : SixthDegree mem)
    (run : AcceptsFrom lib (bindFor ver) post 64 mem) :
    ∃ t, BindState ver n ℓ ptr n width t ∧ SixthDegree t ∧
      AcceptsFrom lib (bindFor ver) post 71 t := by
  have rej := bind_errors ver calls.clean
  obtain ⟨m₁,e₁,r₁⟩ := rej.edge (k := 67) run (by cases ver <;> decide +kernel)
  obtain ⟨m₂,e₂,r₂⟩ := rej.edge (k := 71) r₁ (by cases ver <;> decide +kernel)
  obtain ⟨save,depth⟩ := calls.read_depth st.helper e₁.transition
  have ready := st.held (row_kept save)
  have test : signal (bindFor ver) 67 61 m₁ = some (unequal n num) := by
    rw [←overwrite depth,←overwrite ready.num.1]
    cases ver <;> rfl
  have same := e₂.equal_words rej.top (by cases ver <;> decide +kernel)
    test (by omega) ready.num.2
  subst num
  have held := quiet_saved (keep := bindKeep) e₂.transition calls.clean
    (by cases ver <;> rfl) (by cases ver <;> rfl)
  exact ⟨_,ready.held (row_kept held),(degree.saved save).saved held,r₂⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
