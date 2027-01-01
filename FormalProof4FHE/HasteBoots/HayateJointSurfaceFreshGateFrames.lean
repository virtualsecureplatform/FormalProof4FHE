module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshForwardedGates

@[expose] public section
/-! Every reachable prefix verifier sees a slice of the submitted gate count. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}
variable {note : Erasure.Annotation α T} {func : PureFn}
open Parents (Locals carries keeps moved_slot)
open Loop.Wiring.Prelude (GateSlice Walk)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
open Loop (overwrite)
variable {keep : List Nat} {rows : List Datum} {wiredInput : Bool}
    {fn d : Nat} {e : Datum}
variable {ad : StatementAdapters} {r : Conversion} {wires : Bool}
    {mid : Heap}
open Parents (Nested Front)
open HayateRustUllbcRelocate renaming address → migrate

def GateInput (s : Surface) (n : Nat) (mem : Heap) :=
  s = .wired17 → ProgramAt (Port.entered s n mem) n

def PrefixLengths (k i : Nat) (mem : Heap) :=
  (i = 2 → ProgramAt mem k) ∧ (i ∈ [3,4,7] → GateSlice k mem 3)

theorem initial_lengths (init : GateInput s k mem) :
    PrefixLengths k s.id (Port.entered s k mem) := by
  cases s <;> constructor <;> intro h <;> try contradiction
  all_goals first | exact init rfl | exact ⟨Parents.atCell 11,rfl⟩

theorem keeps_lengths {callee : Nat} (safe : Foreign lib) (service : Adapts lib ad)
    (front : Front s packet k i mem) (prev : PrefixLengths k i mem)
    (allowed : Parents.allowed i j callee = true)
    (step : Nested lib i j callee mem after) : PrefixLengths k callee after := by
  constructor
  · rintro rfl
    exact (front.firstWired (beq_iff_eq.mp allowed)).elim
  intro relevant
  simp only [List.mem_cons,List.not_mem_nil,or_false] at relevant
  rcases relevant with rfl | rfl | rfl
  · simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
    rcases allowed with ⟨rfl,rfl⟩ | impossible
    · exact wired_forward safe service (prev.1 rfl) step
    exact (front.firstPrefix impossible).elim
  · simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    exact nand_forward service (prev.2 (by decide)) step
  · simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    exact general_forward safe (prev.2 (by decide)) step

theorem reached_lengths (safe : Foreign lib) (service : Adapts lib ad)
    (init : Parents.Seed entry.api entry.gates entry.heap packet k)
    (fixed : value push packet = packet) (program : GateInput entry.api entry.gates entry.heap)
    (visit : Reach lib pick entry prefixed.id x mem xs ans y a) :
    GateSlice k (enter prefixed.id mem xs) 3 := by
  have seed := initial_lengths program
  have first : PrefixLengths k entry.api.id (Port.entered entry.api entry.gates entry.heap) :=
    init.size ▸ seed
  have all := Parents.invariant
    (P := fun i m => Front entry.api packet k i m ∧ PrefixLengths k i m)
    ⟨init.front,first⟩ (fun _ _ _ _ _ _ edge call prev =>
      ⟨prev.1.next edge call safe fixed,keeps_lengths safe service prev.1 prev.2 edge call⟩) visit
  exact all.2.2.2 (by decide)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
