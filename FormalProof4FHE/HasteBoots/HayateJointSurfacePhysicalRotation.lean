module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalRegistry

@[expose] public section
/-! Construct all 54 rotation pulls per gate and match every parent answer to the registry's local contribution. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateGoldSix (K)
open HayateAtomic (F V)
open HayateBase (up)
open WhirProofBytes (Vec)
open WhirMultiProof (Raw baseValue)
open HayateDeferredWeights renaming point → fieldPoint, pair → fieldPair
open HayateDeferredBytes (Question)
open HayateScalarMatrix (later vector element mix)
open HayateScalarQuery (After Broadcast cube)
open HayateMatrix (Table)
open FlatMatrixFold (index index_succ_val)
open MatrixFold (Cube foldFirst)
open WhirSharedSumcheck renaming fold → stepRow, folds → foldRows
open HayateDeferredLayout (item Top expands)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

namespace Physical
variable {q : Question} {j : ℕ} {xs : List K} {phys parent : Vec Raw}
open HayateReadRows (Plan)
open HayateReadOpening renaming Entry → CellInput
open HayateDeferredOrder (Stage Stages Column)
open HayateDeferredLayout (Source sub)
open HayateDeferredStages (Slot Good Valid queries ntt column stageAt stages at_stage column_read)
open HayateTableAliases (Compatible)
open HayateSourceSelection (Found)
open HayatePullback (Pull project)
open HayateScalarPull (pull at_point)
variable {W : Type} {r d m idx : ℕ} {p : HayateReadRows.Plan r} {lift : Bool} {u : HayateDeferredLayout.Source p}
    {s : HayateDeferredStages.Slot u} {ys : Fin r → W} {i : Fin p.count} {t : Stage p}
    {x : Fin r}
open HayateDeferredStages (forTable original physical)
open HayateDeferredLayout (empty)
open HayateLocations (Version keyCount)
open HayateLookupRoutes (mainSlots keySlots)
open HayateGeometry (Rotation Switching)
open HayateLookupSources (rotationAddr switchAddr)
open HayateGateProjection (whereAt)
open HayateSourceSelection (Listed)
open HayateStack (roundOuter)
open Feedback (contribution)
variable {v : Version} {k e : ℕ}
variable {p : HayateReadRows.Plan (HayateLocations.count v k)}
    {u : HayateDeferredLayout.Source p} {s : HayateDeferredStages.Slot u}
    {ys : Fin (HayateLocations.count v k) → W}

theorem main_pull (tab : Documents.Tables v k e) (z : HayateCubic.Point (20+e+1))
    (ok : Compatible p ys) (h : HayateDeferredStages.Valid u true)
    (shape : HayateGeometry.Rotation v k p) (maps : u.layout = some (HayateGeometryPlans.maps v k p))
    (ord : Listed u s v true k)
    (query : (queries u s).val = [q]) (plain : (ntt u s).isSome = false)
    (form : Broadcast q ((roundOuter e).point (List.ofFn z))) :
    ∃ read : Circuit.Lookup tab.rotationRows ((stages u h).entry 18) z,
      Addresses ys read ∧ ∀ (i : Fin 18) (g : Fin k),
      row (answer u s (whereAt p v true k g.val i.val)) 0 =
        contribution (HayateLookupRoutes.main v k) (roundOuter e) 18
          (List.ofFn z) (scalars read) i g.val := by
  let a := fun j : Fin (k*54) =>
    let u' := (mainSlots k).symm j
    row (firstRow u s (whereAt p v true k u'.1.val u'.2.1.val)) u'.2.2.val
  have size := rot_size z
  have slots := digit ok h shape maps ord query plain form size
  have all : ∀ j, Reads ((stages u h).entry 18) ys
      (tab.rotationRows.addr j) (tab.rotationRows.low z) (a j) := by
    intro j
    let c := (mainSlots k).symm j
    exact (slots c.1 c.2.1 c.2.2).1
  obtain ⟨read,located,values⟩ := assemble (reg := tab.rotationRows) (z := z) a all
  refine ⟨read,located,?_⟩
  intro i g
  rw [values]
  apply rotation i g form size (slots g i 0).2
  intro b
  simp only [a,Equiv.symm_apply_apply]

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
