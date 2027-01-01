module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitUsedSites

@[expose] public section
/-! Confine each child transcript mutation to the stack slot that owns it. -/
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

theorem used_local (arg : carries 24 j 0 d = true)
    (path : mutableAt 24 j = some [.arg 0])
    (load : ∀ mid, Locals 24 j mem mid → mid (.localSlot d) = Parents.localPointer 122) :
    RowLoans 24 j ℓ usedKeep mem := by
  intro loans hit mid taken xs prep p live
  cases Option.some.inj (path.symm.trans hit)
  cases List.mem_singleton.mp live
  have ref := (prep.argument 0 d arg).trans (congrArg some (load _ prep.body))
  simp [rowLoan,follow,ref,Parents.localPointer,Datum.present,Datum.target,staysOff,base,
    rowTarget,usedKeep]

theorem UsedMethods.childLoan (service : UsedMethods lib)
    (prior : Before lib 24 j origin mem)
    (arg : carries 24 j 0 d = true) (path : mutableAt 24 j = some [.arg 0])
    (chain : Parents.segment usedBack (src::pcs).reverse j src = true)
    (reader : src ∈ usedReads) (reads : pcs.all usedReads.contains = true)
    (first : plainExit [d] 24 src = true) (rest : pcs.all (plainBlock [d] 24) = true)
    (last : (source 24 j).any (fun b => b.body.all (Loop.Wiring.Scratch.operation [d])) = true)
    (safe : apart 24 src off 2 2 d = true)
    (address : ∀ m : Heap, Parents.readPart 24 src off 2 d m = some (Parents.localPointer 122)) :
    RowLoans 24 j ℓ usedKeep mem := by
  apply used_local arg path
  intro mid ops
  obtain ⟨_,_,walk⟩ := prior.segment used_sites.2.2 (by decide) chain
  obtain ⟨_,setup,tail⟩ := walk.uncons
  obtain ⟨_,build,held⟩ := ImportAt.exit (service.read _ reader).imports service.clean setup first
  have kept := stable_walk tail service.clean (fun j h => (service.read j
    (List.contains_iff_mem.mp (List.all_eq_true.mp reads j h))).imports) rest
  rw [(ops.kept last).slot_eq List.mem_cons_self,kept.slot_eq List.mem_cons_self,
    held.slot_eq List.mem_cons_self]
  exact build.set safe address


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
