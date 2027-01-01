module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshParameterReach

@[expose] public section
/-! Preserve the profile, setup and proof at every protected rotation block in all rotation verifiers. -/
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
def rotationRegion : Entry → Nat → Bool
  | .direct16 => directPrefix.contains
  | .batch => Parents.batchRegion
  | .general17 => Parents.nandRegion

theorem rotation_saved (safe : Storage lib) (host : Parents.Host lib)
    (seen : Before lib (role true v) j origin mem)
    (point : rotationRegion v j = true) :
    Existing origin mem := by
  cases v with
  | direct16 =>
    apply (Existing.refl origin).thenKept
    apply seen.kept direct_guard.1 (by decide) point
    intro pc m m' live prior tr
    have member : pc ∈ directPrefix := by simpa using live
    have code := List.all_eq_true.mp direct_guard.2 _ member
    exact (safe.guarded_step rfl tr code
      (fun loan => direct_loans safe prior loan (by decide))).kept
  | batch =>
    exact (Existing.refl origin).thenKept (seen.preserves host.foreign host.drops
      Parents.batch_closed.1 (by decide) point
      Parents.batch_covered (fun _ _ _ => Parents.batch_loans host.foreign))
  | general17 =>
    apply seen.existing host.foreign host.drops Parents.nand_closed.1 (by decide)
      point Parents.nand_covered
    intro pc m₀ m₁ site path earlier step
    rcases List.mem_append.mp site with loan | box
    · exact earlier.thenKept (Parents.nand_loans host.foreign loan path.prior step)
    exact Parents.box_preserves host.boxes host.foreign box path earlier step

theorem rotation_existing (safe : Storage lib) (host : Parents.Host lib)
    (seen : Before lib (role true v) j origin mem)
    (point : j = (rotationPath v).collect ∨ j = (rotationPath v).query) :
    Existing origin mem :=
  rotation_saved safe host seen (by rcases point with rfl | rfl <;> cases v <;> rfl)

theorem RotationOrigin.at_query (init : RotationOrigin lib entry num)
    (visit : VisitedFrame lib pick entry fuel depth (role true v) x mem xs post ans y a ps)
    (seen : Occurs ps (rotationPath v).query p) : ParameterRows p.mem num :=
  (init.frame visit.1).existing
    (rotation_existing init.storage init.host (seen.prefix_run visit.2.2.2) (.inr rfl))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
