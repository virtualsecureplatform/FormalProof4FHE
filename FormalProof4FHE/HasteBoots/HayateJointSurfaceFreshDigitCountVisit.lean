module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountCoverage

@[expose] public section
/-! Obtain the digit row count at every gate of the actual switch frame. -/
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
def afterGateLoop : List Nat := [98,100,102,104,107,112,117,122,128,131,135,141,146,151,154,156,158,161]

set_option maxHeartbeats 170000000 in
theorem gate_exit_required : tracedInterval 20 96 164 afterGateLoop = true := by decide +kernel

theorem batch_before_exit (prior : Before lib 20 164 origin mem) :
    ∃ m, Before lib 20 96 origin m :=
  entered_from prior gate_exit_required (by decide) rfl

def SubmittedCounts (solo : Bool) (k : Nat) (digits : List Datum) :=
  if solo then digits.length = 13
  else digits.length = k ∧ GatePrefix (SizedDigitRow digits) k

theorem CountMethods.submitted (methods : CountMethods lib)
    (ctx : KeyOrigin lib entry packet k) (one : solo = true → k = 1)
    (shape : solo = singleGate entry.api.kind)
    (data : InHeaderPacket packet (digitAddr entry.api) (.vector digits))
    (small : k < 2^64) (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (seen : AtInputCheck lib pick entry solo origin mem) : SubmittedCounts solo k digits := by
  obtain ⟨_,_,_,_,_,_,reach,rfl,prior⟩ := seen
  cases solo
  · obtain ⟨start,packet₀⟩ := ctx.frame (solo := false) reach one
    obtain ⟨_,exit⟩ := batch_before_exit prior
    refine And.intro (batch_outer_count (extra := false) start packet₀ shape data small std exit)
      (methods.checked_all ?_ ?_ exit)
    · exact fun _ here => (ctx.storage.key_live start std read here rfl).gates rfl
    exact fun _ _ _ here idx edge =>
      methods.sized_row start packet₀ shape data std read ctx.storage here idx edge
  obtain ⟨start,packet₀⟩ := ctx.frame (solo := true) reach one
  exact methods.single_count start packet₀ shape data std read ctx.storage prior

theorem extraction_count (ctx : KeyOrigin lib entry packet k)
    (shape : false = singleGate entry.api.kind)
    (data : InHeaderPacket packet (batchVector entry.api true) (.vector rows))
    (small : k < 2^64) (std : PreludeMethods lib radix other)
    (seen : AtInputCheck lib pick entry false origin mem) : rows.length = k := by
  obtain ⟨_,_,_,_,_,_,reach,rfl,prior⟩ := seen
  obtain ⟨start,packet₀⟩ := ctx.frame (solo := false) reach (by simp)
  obtain ⟨_,exit⟩ := batch_before_exit prior
  exact batch_outer_count start packet₀ shape data small std exit

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
