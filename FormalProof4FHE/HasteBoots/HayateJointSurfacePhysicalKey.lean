module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalDigit

@[expose] public section
/-! A switching lookup uses the first row of the original vector with no layout expansion. -/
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

theorem key (ok : Compatible p ys) (h : HayateDeferredStages.Valid u false)
    (shape : HayateGeometry.Switching k p) (ord : Listed u s v false k)
    (query : (queries u s).val = [q]) (plain : (ntt u s).isSome = false)
    (form : Broadcast q xs) (size : xs.length = 11)
    (g : Fin k) (i : Fin 25) :
    let idx := whereAt p v false k g.val i.val
    Reads ((stages u h).entry 11) ys (switchAddr v g i) (xs.take 11)
      (row (answer u s idx) 0) := by
  obtain ⟨a,num,j,slot,addr⟩ := HayateSourceGeometry.switching shape v g i
  have found := HayateSourceSelection.switching (g := g.val) (j := i.val)
    shape (h.stage s) ord g.isLt i.isLt num
  obtain ⟨t,_,values,read⟩ := payload ok h found query plain form (d := 11) (by decide) (by omega)
  have none : u.layout = none := by
    have := h.grouped
    cases e : u.layout <;> simp_all only [Option.isSome_some,Bool.true_eq_false]
  have top := values.2.2.2.2
  simp only [forTable,none,Option.map_none] at top
  have e := read j
  rw [slot,addr,top.2] at e
  exact e

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
