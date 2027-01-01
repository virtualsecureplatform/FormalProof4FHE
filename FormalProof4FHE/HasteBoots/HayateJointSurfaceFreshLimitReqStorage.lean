module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitReqSites

@[expose] public section
/-! Verify storage effects around a read-only slice borrow and local scratch writes. -/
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

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}

theorem ReadOnlyAt.imports (ok : ReadOnlyAt lib i j f) :
    ImportAt lib i j false keep := by
  intro _ _ _ _ _ _ sent
  rw [(ok _ _ _ _ _ sent).2]
  rfl

theorem ImportAt.row (safe : ImportAt lib i j false keep) : RowImport lib i j d keep := by
  intro _ m q _ _ issued sent
  apply List.all_eq_true.mpr
  intro c h
  have ok := List.all_eq_true.mp (safe _ _ _ _ _ issued sent) c h
  unfold allowedWrite offShield at ok
  unfold rowWrite staysOff
  cases eq : (HayateRustUllbcEffects.destination m q.values c).bind base with
  | none => rfl
  | some r =>
    rw [eq] at ok
    cases r with
    | localSlot => exact ok
    | _ => contradiction

theorem ImportAt.exit (safe : ImportAt lib i j false keep)
    (clean : lib.cleanup = Parents.discard)
    (tr : Transition lib i j mem after) (code : plainExit keep i j = true) :
    ∃ m, Locals i j mem m ∧ Loop.Wiring.Kept keep m after := by
  obtain ⟨p,_,_,valid,rfl,rfl,rfl⟩ := tr
  simp only [plainExit,valid.hit,Option.any_some,Bool.and_eq_true] at code
  exact ⟨_,⟨_,valid.hit,valid.localRun⟩,(shield_exit safe clean (no_loans code.2)
    code.1 valid.hit rfl valid.localRun valid.called valid.leaves).kept⟩

def bindBack : Incoming
  | 15 => some 13
  | _ => none

theorem RequestMethods.transcript (methods₀ : RequestMethods lib)
    (prior : Before lib 86 15 origin mem)
    (live : RequestView mem tx ℓ size) :
    mem (.localSlot 27) = txCell tx := by
  obtain ⟨_,_,walk⟩ := prior.segment (back := bindBack) (srcPC := 13) (pcs := [13])
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨m,ops,keep⟩ := ImportAt.exit (keep := [1,27]) methods₀.slice.imports
    methods₀.clean walk.single (by decide +kernel)
  have before := (ops.kept (keep := [1]) (by decide +kernel)).slot_eq List.mem_cons_self
  have addr := before.symm.trans ((keep.slot_eq List.mem_cons_self).symm.trans live.transcript)
  rw [keep.slot_eq (by decide)]
  exact ops.extract (lo := 8) (len := 1) addr (by decide +kernel)
    (fun _ pointer => by rw [←overwrite pointer]; rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
