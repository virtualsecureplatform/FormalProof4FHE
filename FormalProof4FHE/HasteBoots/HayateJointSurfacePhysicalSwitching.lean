module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalRotation

@[expose] public section
/-! Construct all 25 switching pulls per gate at the point used by the compiled key registry. -/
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
variable {p : HayateReadRows.Plan (keyCount k)}
    {u : HayateDeferredLayout.Source p} {s : HayateDeferredStages.Slot u}
    {ys : Fin (keyCount k) → W}

theorem key_pull (tab : Documents.Tables v k e) (z : HayateCubic.Point (10+e+1))
    (ok : Compatible p ys) (h : HayateDeferredStages.Valid u false)
    (shape : HayateGeometry.Switching k p) (ord : Listed u s v false k)
    (query : (queries u s).val = [q]) (plain : (ntt u s).isSome = false)
    (form : Broadcast q ((HayateStack.switching e).point (List.ofFn z))) :
    ∃ read : Circuit.Lookup tab.switchingRows ((stages u h).entry 11) z,
      Addresses ys read ∧ ∀ (i : Fin 25) (g : Fin k),
      row (answer u s (whereAt p v false k g.val i.val)) 0 =
        contribution (HayateLookupRoutes.key v k) (HayateStack.switching e) 11
          (List.ofFn z) (scalars read) i g.val := by
  let a := fun j : Fin (k*25) =>
    let u' := (keySlots k).symm j
    row (answer u s (whereAt p v false k u'.1.val u'.2.val)) 0
  have size := key_size z
  have slots := key ok h shape ord query plain form size
  have all : ∀ j, Reads ((stages u h).entry 11) ys
      (tab.switchingRows.addr j) (tab.switchingRows.low z) (a j) := by
    intro j
    let c := (keySlots k).symm j
    exact slots c.1 c.2
  obtain ⟨read,located,values⟩ := assemble (reg := tab.switchingRows) (z := z) a all
  refine ⟨read,located,?_⟩
  intro i g
  rw [values]
  apply switching i g size
  simp only [a,Equiv.symm_apply_apply]

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
