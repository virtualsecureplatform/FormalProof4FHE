module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalColumn

@[expose] public section
/-! Obtain all three live physical slots of each rotation source, including directly deduplicated sources. -/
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

theorem digit (ok : Compatible p ys) (h : HayateDeferredStages.Valid u true)
    (shape : HayateGeometry.Rotation v k p) (maps : u.layout = some (HayateGeometryPlans.maps v k p))
    (ord : Listed u s v true k)
    (query : (queries u s).val = [q]) (plain : (ntt u s).isSome = false)
    (form : Broadcast q xs) (size : xs.length = 21)
    (g : Fin k) (i : Fin 18) (b : Fin 3) :
    let idx := whereAt p v true k g.val i.val
    Reads ((stages u h).entry 18) ys (rotationAddr v g i b) (xs.take 18)
      (row (firstRow u s idx) b.val) ∧
    Top q (HayateGeometryLayout.layout true) (firstRow u s idx) (answer u s idx) := by
  obtain ⟨⟨a,num,j,slot,addr⟩,ht⟩ := HayateSourceGeometry.rotation shape g i b
  have found := HayateSourceSelection.rotation (g := g.val) (j := i.val)
    shape (h.stage s) ord g.isLt i.isLt num
  obtain ⟨t,sz,values,read⟩ := payload ok h found query plain form (d := 18) (by decide) (by omega)
  have height : HayateGeometry.height v k t.val = 3 := by
    rw [← shape.rows,sz,shape.rows,num,ht]
  have dup : HayateGeometry.duplicated v k t.val := by
    by_contra bad
    simp [HayateGeometry.height,bad] at height
  have top := values.2.2.2.2
  simp only [forTable,maps,Option.map_some,HayateGeometryPlans.maps,
    HayateGeometryLayout.native,decide_eq_true dup] at top
  refine ⟨?_,top⟩
  have e := read j
  rw [slot,addr] at e
  exact e

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
