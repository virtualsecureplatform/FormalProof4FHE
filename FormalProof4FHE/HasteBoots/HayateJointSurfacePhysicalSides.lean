module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalParts

@[expose] public section
/-! Relate the two product segments to the execution on the complete list of oracle tapes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open HayateProfiles (Tape)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateRustSeries (flatten)
open HayateRepresentable (serial mapped)
open HayateRustAccess (page)
open InputIndexedOracle (World)
open Wire (Bytes)

namespace Caller.Documents
open Circuit Circuit.Replay
open HayateDesign (Setup)
open HayateCallList (effective)
variable {b : Bool} {k : Nat} {goal : Statement k → Prop}
    {a : Setup} {w : World} {xs : List Bytes}

theorem product_outcomes (task : Spec (Vectors.index b) k goal)
    (a : Setup) (body : task.P) (raw : List HayateProfiles.Tape) :
    let z := Notice.execute task a body raw
    let c := task.role body
    let p : Pool (Tuple task.r) := pool a (Vectors.index b) 0
    z.x = (c.early p).play.run raw ∧
    z.y = (c.late p z.x z.out).play.run
      ((raw.drop task.xs.length).drop (HayateGkr.calls task.j task.n).length) := by
  erw [Notice.execute,Role.play,serial,serial,mapped]
  exact ⟨rfl,rfl⟩

theorem Products.of_segments (task : Spec (Vectors.index b) k goal) (body : task.P)
    (entry : Entry task.r) (front middle tail : List Bytes)
    (cut : effective xs = front ++ middle ++ tail)
    (size : middle.length = (HayateGkr.calls task.j task.n).length)
    (early : ((task.role body).early (pool a (Vectors.index b) 0)).Verified w front entry)
    (late : let z := Notice.execute task a body (Draws.tapes w xs)
            ((task.role body).late (pool a (Vectors.index b) 0) z.x z.out).Verified w tail entry) :
    Products (b := b) task a body (Notice.execute task a body (Draws.tapes w xs)) entry := by
  have raw : Draws.tapes w xs =
      front.map (page w) ++ (middle.map (page w) ++ tail.map (page w)) := by
    change (effective xs).map (page w) = _
    rw [cut,List.append_assoc,List.map_append,List.map_append]
  obtain ⟨one,two⟩ := product_outcomes (b := b) task a body (Draws.tapes w xs)
  have beginAt := early.valid (middle.map (page w) ++ tail.map (page w))
  rw [← raw,← one] at beginAt
  have last : ((Draws.tapes w xs).drop task.xs.length).drop
      (HayateGkr.calls task.j task.n).length = tail.map (page w) := by
    rw [raw,←early.size,←List.length_map (f := page w),List.drop_left,
      ←size,←List.length_map (f := page w),List.drop_left]
  rw [last] at two
  have endAt := late.valid []
  dsimp only at endAt
  rw [List.append_nil,←two] at endAt
  exact ⟨beginAt.1,beginAt.2,endAt.1,endAt.2⟩

end Caller.Documents

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
