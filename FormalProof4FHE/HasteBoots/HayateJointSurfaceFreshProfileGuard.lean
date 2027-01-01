module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshProfileMethod

@[expose] public section
/-! Compare both public identifiers with the same byte string in local slot 15. -/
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

theorem identifier_compared (checked : ComparesProfiles lib) (loc : compareSite i j = true)
    (tr : Transition lib i j mem after) (pc : Loop.producer i j = some (slot,15))
    (args : Wired i j mem (compared ptr) [15]) (outer : Loop.Wiring.Outer ptr)
    (loaded : ptr.load mem = some ident) (result : after (.localSlot slot) = .bits 0) :
    mem (.localSlot 15) = ident := by
  obtain ⟨m,saved,computed⟩ := (checked _ _ loc).read tr pc args
  rw [result,profileCompare] at computed
  obtain ⟨b,same,eq⟩ := Option.map_eq_some_iff.mp computed
  cases b
  · rw [←saved.slot_eq (by decide)]
    exact compare_id_false same ((saved.load outer).trans loaded)
  exact Nat.one_ne_zero (Datum.bits.inj eq) |>.elim

variable {submitted : Datum}

theorem profile_agreement (checked : ComparesProfiles lib)
    (setup : SetupProfile ident mem)
    (proof : Parents.InputKey packet (Parents.versioned s) mem)
    (stored : ProfileStored s packet submitted) (tests : ProfileTests lib s.kind.outer mem) :
    submitted = ident := by
  obtain ⟨left,answer,right,result,front,stepA,falseA,both,stepB,falseB⟩ := tests
  obtain ⟨idx,key,idField⟩ := setup
  obtain ⟨cell,load,ref⟩ := proof.proof
  have first := identifier_compared (slot := 19) checked (by cases s <;> rfl)
    stepA (by cases s <;> rfl)
    (borrowed_setup _ ((front.slot_eq (by decide)).trans key)) (by intro _; exact nofun)
    ((front.load (by intro _; exact nofun)).trans idField) falseA
  have second := identifier_compared (slot := 22) checked (by cases s <;> rfl)
    stepB (by cases s <;> rfl)
    (borrowed_proof _ ((both.slot_eq (by decide)).trans ((front.slot_eq (by decide)).trans ref)))
    (version_external s cell)
    (stored _ _ ((both.allocations cell).trans ((front.allocations cell).trans load))) falseB
  exact second.symm.trans ((both.slot_eq (by decide)).trans first)

theorem profile_guard (boundary : Cells.Boundary lib) (safe : Foreign lib)
    (checked : ComparesProfiles lib) (init : Parents.Seed entry.api entry.gates entry.heap packet k)
    (fixed : value push packet = packet) (stable : value push ident = ident)
    (setup : (profileField 2 (atCell 7)).load (Port.entered entry.api entry.gates entry.heap) =
      some ident)
    (stored : ProfileStored entry.api packet submitted)
    (outer : Entered lib pick entry entry.api.kind.outer) : submitted = ident := by
  obtain ⟨fuel,depth,x,mem,xs,post,ans,y,a,ps,visited⟩ := outer
  have key := reached_profile safe init fixed stable setup visited.1
  have proof := front_input (Parents.front_of_reach init safe fixed visited.1)
  exact profile_agreement checked key proof stored (profile_path boundary safe visited)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
