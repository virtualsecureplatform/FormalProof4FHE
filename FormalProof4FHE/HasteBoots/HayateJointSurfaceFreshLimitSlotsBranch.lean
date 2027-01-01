module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitSlotsOperands

@[expose] public section
/-! Recover the actual incoming edge at each side of the borrow-count branch. -/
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

theorem incoming_edge (prior : Before lib i j origin mem) (nonzero : j ≠ 0) :
    ∃ d m, Before lib i d origin m ∧ OnEdge lib i d j m mem := by
  obtain ⟨_,_,_,_,_,ps,_,run,pre,p,tail,eq,here,_,rfl⟩ := prior
  obtain ⟨front,q,rfl,valid,next,heap,_⟩ := Loop.previous run eq (by rwa [here])
  rw [List.append_assoc] at eq
  exact ⟨_,q.mem,(show Occurs ps q.number q from
    ⟨List.mem_iff_append.mpr ⟨front,p::tail,eq⟩,rfl⟩).prefix_run run,
    ⟨⟨q,_,_,valid,rfl,by rwa [←here],rfl,heap⟩⟩⟩

def digitLink (j : Nat) : Nat → Bool
  | 27 | 28 => j == 25
  | 30 => j == 27 || j == 32
  | 32 => j == 28
  | _ => true

theorem digit_links (b : Bool) : edgeChecks (stackFrame b) digitLink = true := by
  cases b <;> decide +kernel

theorem digit_select (edge : OnEdge lib (stackFrame b) 25 dst mem after)
    (flag : mem (.localSlot (digitReg b 28)) = .bits b.toNat) :
    dst = if b then 27 else 28 := by
  obtain ⟨⟨p,_,_,valid,here,next,rfl,rfl⟩⟩ := edge
  have no : (source (stackFrame b) 25).any (fun b => quiet b.exit) = true := by
    cases b <;> decide +kernel
  have result : (Loop.Wiring.Scratch.plainStep lib.cleanup (stackFrame b) 25 p.mem).map
      Prod.fst = some (some (if b then 27 else 28)) := by
    rw [←overwrite flag]
    cases b <;> rfl
  rw [←here,valid.hit,Option.any_some] at no
  simp only [Loop.Wiring.Scratch.plainStep,←here,valid.hit,Option.bind_eq_bind,Option.bind_some,
    no,ite_true,valid.localRun,←quiet_frame valid.called no,valid.leaves,next,Option.map_some,
    Option.some.injEq] at result
  exact result

theorem DigitMethods.branch (service : DigitMethods lib radix)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (init : BasisAt b origin) (prior : Before lib (stackFrame b) j origin mem)
    (here : j = 27 ∨ j = 28) :
    j = (if b then 27 else 28) ∧ mem (.localSlot (digitReg b 20)) = .bits (basisDigits b) := by
  obtain ⟨d,m,seen,edge⟩ := incoming_edge prior (by omega)
  have code := edge.allowed (by cases b <;> decide) (digit_links b)
  have eq : d = 25 := by rcases here with rfl | rfl <;> exact beq_iff_eq.mp code
  subst d
  obtain ⟨digits,flag⟩ := service.operands std plan init seen
  exact ⟨digit_select edge flag,edge.transition.retained std.safe digits
    (by cases b <;> decide +kernel)⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
