module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitSlotsBranch

@[expose] public section
/-! Derive the borrow lengths, including the executed usize saturating subtraction. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace away root_eq)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000
namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps Sends Nested Before)
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (Walk Transition)
variable {α S : Type} {i j k n d r size tx ℓ : Nat}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {origin mem post after taken middle : Heap} {xs rows slots : List Datum}
    {a₀ : Addr} {cell : Datum}
variable {src dst fn u v h t off : Nat}
open Parents (apart reborrow)
open HayateRustUllbcEffects (follow base)
open Parents (mutableAt)
variable {keep pcs : List Nat} {b : Bool} {back : Incoming} {F : Heap → Prop}
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open Loop.Wiring.Prelude (Radix Other mainConfig keyConfig okValue decomp readReceiver)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring (Wired)
variable {packet : Datum} {api : Surface} {radix : Radix} {other : Other} {pay : Datum}
    {a : Call α} {x y : S} {ans : Reply}
variable {mode : PureFn} {addr : Addr} {p : Passage S} {fuel depth : Nat}
open Parents (localPointer readPart)
open Loop (quiet_frame)

def borrowDigits (b : Bool) := if b then 2 else 12

def SlotFactors (b : Bool) (m : Heap) :=
  m (.localSlot (digitReg b 20)) = .bits (basisDigits b) ∧
  m (.localSlot (digitReg b 30)) = .bits (borrowDigits b)

theorem DigitMethods.factors (service : DigitMethods lib radix)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (init : BasisAt b origin) (prior : Before lib (stackFrame b) 30 origin mem) :
    SlotFactors b mem := by
  obtain ⟨d,m,seen,edge⟩ := incoming_edge prior (by decide)
  have code := edge.allowed (by cases b <;> decide) (digit_links b)
  simp only [digitLink,Bool.or_eq_true,beq_iff_eq] at code
  rcases code with rfl | rfl
  · obtain ⟨flag,read⟩ := service.branch std plan init seen (.inl rfl)
    cases b with
    | false => contradiction
    | true =>
      refine ⟨edge.transition.retained std.safe read (by decide +kernel),?_⟩
      apply edge.transition.observed
      intro _ _ _
      rfl
  obtain ⟨d,before,earlier,sub⟩ := incoming_edge seen (by decide)
  have id : d = 28 := beq_iff_eq.mp (sub.allowed (by cases b <;> decide) (digit_links b))
  subst d
  obtain ⟨flag,read⟩ := service.branch std plan init earlier (.inr rfl)
  cases b with
  | true => contradiction
  | false =>
    have wire : Wired 16 28 before [.bits 13,.bits 1] [] := by
      rw [←overwrite read]
      exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
    have count : m (.localSlot 29) = .bits 12 :=
      service.subtract.provides.uniform sub.transition (d := 29) (k := 500)
        (by decide +kernel) wire (fun _ => rfl)
    have held := unchanged_import sub.transition service.clean (keep := [19])
      service.subtract.imports (by decide +kernel)
    exact ⟨edge.transition.retained std.safe
        ((held.slot_eq List.mem_cons_self).trans read) (by decide +kernel),
      edge.transition.retained std.safe count (by decide +kernel)⟩

def slotTake (b : Bool) := if b then 10 else 7

theorem slot_arithmetic (ops : Locals (stackFrame b) 30 mem after)
    (input₀ : SlotFactors b mem) : after (.localSlot (slotReg b)) = .bits (basisSlots b) := by
  obtain ⟨raw,hit,run⟩ := ops
  obtain ⟨mid,first,rest⟩ := Loop.Wiring.Scratch.splitSteps (n := slotTake b) run
  have kept : (source (stackFrame b) 30).any (fun z => (z.body.drop (slotTake b)).all
      (Loop.Wiring.Scratch.operation [slotReg b])) = true := by cases b <;> decide +kernel
  rw [hit,Option.any_some] at kept
  have live : ((source (stackFrame b) 30).bind
      (fun z => localSteps (z.body.take (slotTake b)) mem)).map
      (fun m => m (.localSlot (slotReg b))) = some (.bits (basisSlots b)) := by
    rw [←overwrite input₀.1,←overwrite input₀.2]
    cases b <;> rfl
  rw [hit,Option.bind_some,first,Option.map_some,Option.some.injEq] at live
  exact ((Loop.Wiring.Scratch.locals_kept rest kept).slot_eq List.mem_cons_self).trans live


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
