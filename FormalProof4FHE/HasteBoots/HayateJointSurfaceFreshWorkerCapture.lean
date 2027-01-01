module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWorkerRegions

@[expose] public section
/-! Read a transcript receiver from the transported closure and preserve the captured fields. -/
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
def allocated (cell : Nat) : Datum := .pointer (.root (.allocation cell)) none

def captured (tag transcript : Nat) (tail : List Datum) :=
  Datum.data tag none (allocated transcript :: tail)

structure HoldsClosure (tag cell transcript : Nat) (tail : List Datum) (mem : Heap) : Prop where
  receiver : mem (.localSlot 1) = allocated cell
  fields : mem (.allocation cell) = captured tag transcript tail
  separate : cell ≠ transcript

theorem HoldsClosure.forward (h : HoldsClosure tag cell transcript tail mem)
    (saved : Saved [1] cell mem after) : HoldsClosure tag cell transcript tail after :=
  ⟨(saved.slot _ List.mem_cons_self).trans h.receiver,saved.allocation.trans h.fields,h.separate⟩

theorem HoldsClosure.backward (h : HoldsClosure tag cell transcript tail after)
    (saved : Saved [1] cell mem after) : HoldsClosure tag cell transcript tail mem :=
  ⟨(saved.slot _ List.mem_cons_self).symm.trans h.receiver,saved.allocation.symm.trans h.fields,h.separate⟩

theorem allocation_set (arg : mem (.allocation cell) = r) :
    replace mem (.allocation cell) r = mem := by
  funext loc
  by_cases eq : loc = .allocation cell
  · subst loc
    exact (root_eq ..).trans arg.symm
  exact HayateRustUllbcStore.away eq

theorem HoldsClosure.copy (h : HoldsClosure tag cell transcript tail mem)
    (ok : Locals i j mem after) (safe : apart i j off len 1 d = true)
    (extract : ∀ m, HoldsClosure tag cell transcript tail m →
      readPart i j off len d m = some (allocated transcript)) :
    after (.localSlot d) = allocated transcript := by
  obtain ⟨b,found,steps⟩ := ok
  simp only [apart,found,Option.any_some,Bool.and_eq_true] at safe
  obtain ⟨left,init,rest⟩ := Loop.Wiring.Scratch.splitSteps (n := off) steps
  obtain ⟨right,selected,suffix⟩ := Loop.Wiring.Scratch.splitSteps (n := len) rest
  have got := extract left (h.forward (.of_kept _ (locals_kept init safe.1)))
  simp only [readPart,found,Option.bind_eq_bind,Option.bind_some,selected,pure,
    Option.some.injEq] at got
  exact ((locals_kept suffix safe.2).slot_eq (List.mem_singleton_self _)).trans got

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
