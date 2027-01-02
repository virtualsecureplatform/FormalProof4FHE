module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBundleWrappers

@[expose] public section
/-! Lift the wrapper proofs to every reachable call that constructs the parameter record. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
variable {prop₀ : BundleFact}

def BundleFact.prefix (prop₀ : BundleFact) (i : Nat) (mem : Heap) :=
  (31 ≤ i → i ≤ 34 → False) ∧ (i ≤ 4 → prop₀.input mem)

theorem BundleFact.next (prev : prop₀.prefix i mem) (safe : Foreign lib)
    (edge : Parents.allowed i j k = true) (step : Nested lib i j k mem after) :
    prop₀.prefix k after := by
  constructor
  · intro lo hi
    interval_cases k <;> contradiction
  intro small
  interval_cases k
  · have e : i = 31 := beq_iff_eq.mp edge
    exact (prev.1 (by omega) (by omega)).elim
  · have e : i = 32 := beq_iff_eq.mp edge
    exact (prev.1 (by omega) (by omega)).elim
  · have e : i = 34 := beq_iff_eq.mp edge
    exact (prev.1 (by omega) (by omega)).elim
  · simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
    rcases edge with ⟨rfl,rfl⟩ | bad
    · exact BundleFact.wired (prev.2 (by decide)) safe step
    exact (prev.1 (by omega) (by omega)).elim
  simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at edge
  obtain ⟨rfl,rfl⟩ := edge
  exact BundleFact.v17 (prev.2 (by decide)) safe step

theorem BundleFact.reach
    (data : prop₀.holds entry.heap (.root (.allocation 0)))
    (safe : Foreign lib) (seen : Reach lib pick entry i x mem xs ans y a) (small : i ≤ 4) :
    prop₀.input (MachineCode.enter i mem xs) := by
  have start : prop₀.prefix entry.api.id (Port.entered entry.api entry.gates entry.heap) :=
    ⟨by cases entry.api <;> decide,fun _ => BundleFact.initial data entry.api entry.gates⟩
  exact (Parents.invariant (P := prop₀.prefix) start
    (fun _ _ _ _ _ _ edge step prev => BundleFact.next prev safe edge step) seen).2.2 small

def BundlePrefix (num : Option Nat) (i : Nat) (mem : Heap) :=
  (31 ≤ i → i ≤ 34 → False) ∧ (i ≤ 4 → BundleRows mem num)

theorem BundlePrefix.next (prev : BundlePrefix num i mem) (safe : Foreign lib)
    (edge : Parents.allowed i j k = true) (step : Nested lib i j k mem after) :
    BundlePrefix num k after :=
  BundleFact.next (prop₀ := rowFact num) prev safe edge step

theorem bundle_reach
    (data : RoleRows entry.heap (profileRole (.root (.allocation 0)) 0) num)
    (safe : Foreign lib) (seen : Reach lib pick entry i x mem xs ans y a) (small : i ≤ 4) :
    BundleRows (enter i mem xs) num :=
  BundleFact.reach (prop₀ := rowFact num) data safe seen small

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
