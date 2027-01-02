module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountReads

@[expose] public section
/-! Recover the direct 13-digit length from the submitted packet and Rust branch. -/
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
def afterSingleCount : List Nat := [56,58,60,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,78,80,83,86,89,90,92,95,97,99,
   101,105,108,111,112,113,114]

set_option maxHeartbeats 180000000 in
theorem single_count_path :
    tracedInterval 19 54 116 afterSingleCount = true ∧
    edgeChecks 19 (fun a b => b != 54 || a == 51) = true ∧
    edgeChecks 19 (fun a b => b != 51 || a == 49) = true ∧
    checksZero 19 51 54 64 = true := by decide +kernel

theorem CountMethods.single_length (methods : CountMethods lib)
    (src₀ : KeyPacket api packet mem) (shape : true = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits))
    (step : Transition lib 19 49 mem after) : Loop.Word after 65 digits.length := by
  obtain ⟨ℓ,_,cell,ref⟩ := src₀
  refine methods.single.vec_length (fn := 153) step rfl ?_ (digit_outer api ℓ) (data _ _ cell)
  rw [←overwrite ref]
  cases api <;> first | contradiction | exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem CountMethods.single_count (methods : CountMethods lib)
    (start : KeyFrame true k origin) (packet₀ : KeyPacket api packet origin)
    (shape : true = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits))
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (safe : Storage lib) (seen : Before lib 19 116 origin mem) : digits.length = 13 := by
  obtain ⟨path,branch,call,zero⟩ := single_count_path
  obtain ⟨_,done⟩ := entered_from seen path (by decide) rfl
  obtain ⟨_,atTest,pass⟩ := incoming_only done (by decide) (by decide) branch
  obtain ⟨_,atLen,get⟩ := incoming_only atTest (by decide) (by decide) call
  have src₀ := packet₀.saved (safe.key_live start std read atLen rfl).inputs
  have size := methods.single_length src₀ shape data get.transition
  have expected := (safe.key_live start std read atTest rfl).digits
  apply pass.equal_words (by decide) zero _ size.2 (by decide)
  rw [←overwrite expected,←size.store]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
