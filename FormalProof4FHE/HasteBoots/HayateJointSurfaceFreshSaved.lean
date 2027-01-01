module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshNestedStep

@[expose] public section
/-! Preserve local counters and a distinct closure cell across a mutable transcript loan. -/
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
structure Saved (keep : List Nat) (cell : Nat) (mem after : Heap) : Prop where
  slot : ∀ d ∈ keep, after (.localSlot d) = mem (.localSlot d)
  allocation : after (.allocation cell) = mem (.allocation cell)

theorem Saved.refl (keep : List Nat) (cell : Nat) (mem : Heap) :
    Saved keep cell mem mem := ⟨fun _ _ => rfl,rfl⟩

theorem Saved.trans (a : Saved keep l mem mid) (b : Saved keep l mid after) :
    Saved keep l mem after :=
  ⟨fun d ok => (b.slot d ok).trans (a.slot d ok),b.allocation.trans a.allocation⟩

theorem Saved.of_kept (l : Nat) (h : Loop.Wiring.Kept keep mem after) :
    Saved keep l mem after := ⟨fun _ p => h.slot_eq p,h.allocations _⟩

theorem Saved.of_shield (l : Nat) (h : Shielded false keep mem after) :
    Saved keep l mem after := ⟨fun _ p => h.slot p,h _ rfl⟩

theorem Saved.thin (h : Saved keep l mem after) (small : ∀ r ∈ hold, r ∈ keep) :
    Saved hold l mem after :=
  ⟨fun r p => h.slot _ (small r p),h.allocation⟩

theorem Saved.replace (keep : List Nat) (r : Datum) (diff : l ≠ k) :
    Saved keep l mem (HayateRustUllbcStore.replace mem (.allocation k) r) :=
  ⟨fun _ _ => HayateRustUllbcStore.away (by simp),
    HayateRustUllbcStore.away (by simpa using diff)⟩

theorem NestedStep.one (step : NestedStep lib keep i j k mem after mid taken post written xs ans)
    (path : paths k = [.arg 0])
    (receiver : xs[0]? = some (.pointer (.root (.allocation d)) none)) (diff : l ≠ d) :
    Saved keep l mem after := by
  have updates := step.changes
  have writes := step.changed
  rw [path] at updates
  refine (Saved.of_kept _ step.early).trans (Saved.trans ?_ (Saved.of_kept _ step.placed))
  generalize ans.changes = changes at updates writes
  cases updates with
  | cons head tail =>
    cases tail
    obtain ⟨a,v,_,_,rfl⟩ := head
    simp only [effects,List.foldlM_cons,HayateRustUllbcEffects.apply,destination,follow,
      receiver,Datum.present,Datum.target,Option.bind_eq_bind,Option.bind_some,
      HayateRustUllbcStore.store,List.foldlM_nil] at writes
    cases writes
    exact Saved.replace _ _ diff

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
