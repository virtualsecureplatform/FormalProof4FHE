module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWorkerStep

@[expose] public section
/-! Recover the relocated closure from a completed gate callback. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len tag cell transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
theorem Storage.worker_return (safe : Storage lib) (active : worker wkr)
    (step : NestedStep lib keep i j wkr mem after mid taken post written xs ans)
    (receiver : xs[0]? = some (allocated (2 * closureSlot wkr)))
    (cap : taken (.allocation (2 * closureSlot wkr)) = captured (closureTag wkr) transcript tail)
    (diff : 2 * closureSlot wkr ≠ transcript) :
    post (.allocation (workerCell wkr)) = value push (captured (closureTag wkr) transcript tail) := by
  obtain ⟨_,_,_,_,frame⟩ := step.child
  refine safe.worker_preserves active frame (transcript := 2 * transcript + 1)
    (tail := HayateRustUllbcRelocate.mapValues push tail) ⟨MachineCode.arg frame.size receiver,?_,?_⟩
  · exact (mirror _ taken xs (.allocation (2 * closureSlot wkr))).trans (congrArg (value push) cap)
  unfold workerCell
  omega

theorem worker_paths (active : worker wkr) :
    paths wkr = [.arg 0,.field (.deref (.arg 0)) (.adt (closureTag wkr) none) 0] := by
  rcases active with rfl | rfl | rfl <;> rfl

theorem worker_effects (active : worker wkr)
    (receiver : xs[0]? = some (allocated (2 * closureSlot wkr)))
    (cap : taken (.allocation (2 * closureSlot wkr)) = captured (closureTag wkr) transcript tail)
    (ret : post (.allocation (workerCell wkr)) = value push (captured (closureTag wkr) transcript tail))
    (updates : Updates taken xs post (paths wkr) cs)
    (writes : effects taken xs cs = some written) :
    ∃ r, written = replace taken (.allocation transcript) r := by
  rw [worker_paths active] at updates
  cases updates with
  | cons head rest =>
    cases rest with
    | cons other final =>
      cases final
      obtain ⟨a,v,addr,got,rfl⟩ := head
      obtain ⟨_,w,_,_,rfl⟩ := other
      simp [follow,receiver,allocated,Datum.present,Datum.target] at addr
      subst a
      have eq : value push (captured (closureTag wkr) transcript tail) = value push v := by
        change (post (.allocation (workerCell wkr))).present = _ at got
        rw [ret] at got
        exact Option.some.inj got
      have restored := congrArg HayateRustUllbcEscape.exportValue eq
      simp only [HayateRustUllbcEscape.imported,Option.some.injEq] at restored
      subst v
      simp only [effects,List.foldlM_cons,HayateRustUllbcEffects.apply,destination,follow,
        receiver,allocated,Datum.present,Datum.target,Option.bind_eq_bind,Option.bind_some,
        HayateRustUllbcStore.store,List.foldlM_nil,Addr.load,cap,captured,Datum.fields,eq_self,
        and_self,ite_true,List.getElem?_cons_zero] at writes
      cases writes
      exact ⟨w,congrArg (fun m => replace m (.allocation transcript) w) (allocation_set cap)⟩

theorem Storage.worker_writeback (safe : Storage lib) (active : worker wkr)
    (step : NestedStep lib keep i j wkr mem after mid taken post written xs ans)
    (receiver : xs[0]? = some (allocated (2 * closureSlot wkr)))
    (cap : mem (.allocation (2 * closureSlot wkr)) = captured (closureTag wkr) transcript tail)
    (diff : 2 * closureSlot wkr ≠ transcript) :
    Saved keep (2 * closureSlot wkr) mem after := by
  have fields := (step.early.allocations _).trans cap
  have ret := safe.worker_return active step receiver fields diff
  obtain ⟨_,rfl⟩ := worker_effects active receiver fields ret step.changes step.changed
  exact (Saved.of_kept _ step.early).trans ((Saved.replace _ _ diff).trans (.of_kept _ step.placed))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
