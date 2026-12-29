module
public import FormalProof4FHE.HasteBoots.HayateTerminalLeaf
public import FormalProof4FHE.HasteBoots.HayateViewRows
public import FormalProof4FHE.HasteBoots.HayateRole

@[expose] public section
/-!
# Certification of the Mult-GKR terminal equations after cache completion

The equality of the row labels is checked before cache completion.
For every final cache, these labels give compatible received words.
The projected source values therefore authenticate the GKR jobs
on the very same candidate as the opened stage.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpenedLeaf

open HayateStagePrefix (Format)
open HayateParcel (Parcel)
open HayateRole (Certified)
open HayateViewRows (entry rows)
open HayateTableAliases (Compatible)
open HayateReadRows (Plan)
open HayateComponent (consistent)
open HayateDeferredEval (Correct)
open HayateDeferredParser (readEntry)
open HayateLocations (Version count keyCount)
open HayateGeometry (Rotation Switching)
open HayateGeometryPlans (Consistent)
open HayateHistory (Page)
open HayateProfiles (Tape)
open HayateStageView (Ordered equal)
open HayateProjectionGuard (Guard)
open HayateTerminalLeaf (Check authenticated)
open HayateLookupRequests (main key)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateLookupPoint (full)
open HayateBundles (Tuple)
open HayateMultiplicity (Provided)
open HayatePayload (Stream)
open HayateGkr (Data Output)
open NativeRootMessage (Digest)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

variable {r d k e : ℕ} {bs : List Bool} {ctx : Digest} {z : Page} {l : List Tape}
    {v : Version} {xs : Stream}

section General
variable {p : Plan r} {fmt : Format d r bs} (t : Parcel fmt)

theorem compatible (agree : Compatible p (rows t)) (db : Cache) :
    Compatible p (t.found db).stage.ys :=
  fun i j h g a b eq => t.same _ _ (agree i j h g a b eq) db

theorem correct (db : Cache) {u : Tuple r}
    (mem : u ∈ (t.found db).stage.code.list (t.found db).stage.ys)
    (claims : consistent (t.found db).stage u) :
    Correct (entry t.sent.stage) (HayateBase.rows d u) d := by
  have eq := congrArg entry (t.batch db)
  change entry t.sent.stage = entry (t.found db).stage at eq
  rw [eq]
  exact HayateDeferredEval.recovered (t.found db).base mem _ claims

end General

theorem rotation {p : Plan (count v k)} {fmt : Format 18 (count v k) bs} (t : Parcel fmt)
    (jobs : Data (Tuple (count v k)) 17 (20+e)) (out : Output 17 (20+e))
    (point : List.ofFn out.tree.point = full true k e l) (size : k ≤ 2^e)
    (proof : Provided (rotationPlan v k e) xs 0 jobs.tasks)
    (shape : Rotation v k p) (layout : Consistent v k p z)
    (ok : Compatible p (rows t))
    (ord : Ordered p ctx true z (HayateStageOrder.rotation v k (equal p)))
    (guard : Guard p v k e ctx true z l)
    (read : readEntry p ctx true k z = some (entry t.sent.stage))
    (check : Check main z true out) (db : Cache) :
    Certified (t.found db).stage jobs out := by
  intro u mem claims
  apply authenticated main (HayateLookupSources.rotation v k e) jobs proof out u _ check
  rw [point]
  exact HayateProjectedSources.rotation size shape layout (compatible t ok db)
    (t.found db).base mem ord guard read (correct t db mem claims)

theorem switching {p : Plan (keyCount k)} {fmt : Format 11 (keyCount k) bs} (t : Parcel fmt)
    (jobs : Data (Tuple (keyCount k)) 12 (10+e)) (out : Output 12 (10+e))
    (point : List.ofFn out.tree.point = full false k e l) (size : k ≤ 2^e)
    (proof : Provided (switchingPlan v k e) xs 1 jobs.tasks)
    (shape : Switching k p) (ok : Compatible p (rows t))
    (ord : Ordered p ctx false z (HayateStageOrder.switching v k (equal p)))
    (guard : Guard p v k e ctx false z l)
    (read : readEntry p ctx false k z = some (entry t.sent.stage))
    (check : Check key z false out) (db : Cache) :
    Certified (t.found db).stage jobs out := by
  intro u mem claims
  apply authenticated key (HayateLookupSources.switched v k e) jobs proof out u _ check
  rw [point]
  exact HayateProjectedSources.key size shape (compatible t ok db) (t.found db).base mem
    ord guard read (correct t db mem claims)

end
end FormalProof4FHE.HasteBoots.HayateOpenedLeaf
