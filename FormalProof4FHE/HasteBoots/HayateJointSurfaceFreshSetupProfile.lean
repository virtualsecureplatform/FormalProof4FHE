module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshProfilePath

@[expose] public section
/-! Carry the profile identifier in the borrowed public setup across v17 wrappers. -/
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
def profileField (decl : Nat) (ptr : Addr) := ptr.field (.adt decl none) 0

def SetupProfile (ident : Datum) (mem : Heap) :=
  ∃ idx, mem (.localSlot 2) = .pointer (atCell idx) none ∧
    (profileField 2 (atCell idx)).load mem = some ident

theorem pass_profile {proof : Addr} (sent : Parents.Pass i mem after (atCell idx) proof)
    (field : (profileField 2 (atCell idx)).load mem = some ident)
    (fixed : value push ident = ident) : SetupProfile ident after :=
  ⟨2*idx+1,sent.setup,(sent.storage.load (by intro _; exact nofun) field).trans
    (congrArg some fixed)⟩

def HoldsProfile (ident : Datum) (i : Nat) (mem : Heap) :=
  i ∈ [0,1,2,3,4] → SetupProfile ident mem

theorem keeps_profile {callee : Nat}
    (front : Front s packet k i mem) (prev : HoldsProfile ident i mem)
    (safe : Foreign lib) (allowed : Parents.allowed i j callee = true)
    (step : Parents.Nested lib i j callee mem after) (fixed : value push ident = ident) :
    HoldsProfile ident callee after := by
  intro relevant
  simp only [List.mem_cons,List.not_mem_nil,or_false] at relevant
  rcases relevant with rfl | rfl | rfl | rfl | rfl
  · exact (front.firstDirect (beq_iff_eq.mp allowed)).elim
  · exact (front.firstBatch (beq_iff_eq.mp allowed)).elim
  · exact (front.firstWired (beq_iff_eq.mp allowed)).elim
  · simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
    rcases allowed with ⟨rfl,rfl⟩ | impossible
    · obtain ⟨_,_,_,_,ptr⟩ := front.wired rfl
      obtain ⟨_,key,field⟩ := prev (by decide)
      exact pass_profile (step.wired safe key ptr) field fixed
    exact (front.firstPrefix impossible).elim
  · simp only [Parents.allowed,Bool.and_eq_true,beq_iff_eq] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    obtain ⟨_,_,_,_,ptr⟩ := front.nand rfl
    obtain ⟨_,key,field⟩ := prev (by decide)
    exact pass_profile (step.v17 safe key ptr) field fixed

theorem reached_profile (safe : Foreign lib) (init : Parents.Seed entry.api entry.gates entry.heap packet k)
    (fixed : value push packet = packet) (stable : value push ident = ident)
    (field : (profileField 2 (atCell 7)).load (Port.entered entry.api entry.gates entry.heap) =
      some ident)
    (reached : Reach lib pick entry entry.api.kind.outer x mem xs ans y a) :
    SetupProfile ident (enter entry.api.kind.outer mem xs) := by
  have seed : SetupProfile ident (Port.entered entry.api entry.gates entry.heap) :=
    ⟨7,by cases entry.api <;> rfl,field⟩
  have all := Parents.invariant
    (P := fun i m => Front entry.api packet k i m ∧ HoldsProfile ident i m)
    ⟨init.front,fun _ => seed⟩ (fun _ _ _ _ _ _ edge call prev =>
      ⟨prev.1.next edge call safe fixed,keeps_profile prev.1 prev.2 safe edge call stable⟩) reached
  exact all.2.2 (by cases entry.api <;> decide)

theorem front_input (seen : Front s packet k s.kind.outer mem) :
    Parents.InputKey packet (Parents.versioned s) mem := by
  cases s with
  | direct16 => exact (seen.single rfl).2
  | batch16 => exact (seen.batch rfl).2.1
  | nand17 | wired17 => exact (seen.general rfl).2

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
