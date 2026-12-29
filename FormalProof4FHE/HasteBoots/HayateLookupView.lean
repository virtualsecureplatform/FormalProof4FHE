module
public import FormalProof4FHE.HasteBoots.HayateViewRows
public import FormalProof4FHE.HasteBoots.HayateLookupBackend

@[expose] public section
/-!
# A concrete registry and opening view at the observed terminal

Given the decoded GKR jobs and the normalized batch, construct a
single registry with those jobs, all gate mappings, and a view
using exactly the submitted stage. Its physical addresses remain
valid for every final word reconstruction.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupView

open HayateLocations (Version count keyCount)
open HayateReadRows (Plan)
open HayateRegistry (Registry)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateLookupPoint (full)
open HayateHistory (Page)
open HayateProfiles (Tape)
open HayateGeometry (Rotation Switching)
open HayateStagePrefix (Format)
open HayateStageView (Ordered equal)
open HayateProjectionGuard (Guard)
open HayateDeferredParser (readEntry)
open HayateTableAliases (Compatible)
open HayateMultiplicity (Provided)
open HayateViewRows (Realized rows entry)
open HayateCubic (Point)
open HayateGkr (Data)
open HayateBundles (Tuple)
open HayateParcel (Parcel)
open NativeRootMessage (Digest)
open HayatePayload (Stream)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

variable {k e : ℕ} {v : Version} {bs : List Bool} {z : Page} {l : List Tape}
    {ctx : Digest} {xs : Stream}

theorem rotation {p : Plan (count v k)} {fmt : Format 18 (count v k) bs}
    (t : Parcel fmt) (jobs : Data (Tuple (count v k)) 17 (20+e))
    (x : Point (20+e+1)) (point : List.ofFn x = full true k e l) (size : k ≤ 2^e)
    (proof : Provided (rotationPlan v k e) xs 0 jobs.tasks)
    (shape : Rotation v k p) (ok : Compatible p (rows t))
    (ord : Ordered p ctx true z (HayateStageOrder.rotation v k (equal p)))
    (guard : Guard p v k e ctx true z l)
    (read : readEntry p ctx true k z = some (entry t.sent.stage)) :
    ∃ a : Registry (count v k) 18 (k*54) 17 (20+e),
      a.layout = HayateStack.roundOuter e ∧ a.data = jobs ∧
      (∀ gate, HayateMapping.Main v gate a) ∧ Realized a t x := by
  obtain ⟨a,layout,addr,data,all⟩ := HayateLookupBackend.rotation size jobs proof
  refine ⟨a,layout,data,all,HayateViewRows.realize a t x ?_⟩
  intro i
  rw [Registry.low,layout,point,addr]
  exact HayateSourceCoverage.rotation shape ok ord guard read i

theorem switching {p : Plan (keyCount k)} {fmt : Format 11 (keyCount k) bs}
    (t : Parcel fmt) (jobs : Data (Tuple (keyCount k)) 12 (10+e))
    (x : Point (10+e+1)) (point : List.ofFn x = full false k e l) (size : k ≤ 2^e)
    (proof : Provided (switchingPlan v k e) xs 1 jobs.tasks)
    (shape : Switching k p) (ok : Compatible p (rows t))
    (ord : Ordered p ctx false z (HayateStageOrder.switching v k (equal p)))
    (guard : Guard p v k e ctx false z l)
    (read : readEntry p ctx false k z = some (entry t.sent.stage)) :
    ∃ a : Registry (keyCount k) 11 (k*25) 12 (10+e),
      a.layout = HayateStack.switching e ∧ a.data = jobs ∧
      (∀ gate : Fin k, HayateMapping.SwitchAt v gate a) ∧ Realized a t x := by
  obtain ⟨a,layout,addr,data,all⟩ := HayateLookupBackend.switching size jobs proof
  refine ⟨a,layout,data,all,HayateViewRows.realize a t x ?_⟩
  intro i
  rw [Registry.low,layout,point,addr]
  exact HayateSourceCoverage.switching shape ok ord guard read i

end
end FormalProof4FHE.HasteBoots.HayateLookupView
