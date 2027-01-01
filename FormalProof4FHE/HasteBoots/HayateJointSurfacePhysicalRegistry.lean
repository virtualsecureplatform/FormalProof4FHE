module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalKey

@[expose] public section
/-! Assemble the pointwise slot witnesses into a lookup for the exact registry entry. -/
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

variable {g c n : ℕ} {entry : CellInput r} {reg : HayateRegistry.Registry r d g c n}
    {z : HayateCubic.Point (n+1)}

def Addresses (ys : Fin r → W) (read : Circuit.Lookup reg entry z) :=
  ∀ i, ys (entry.2.addr (read.pull i).slot) = ys (reg.addr i)

def scalars (read : Circuit.Lookup reg entry z) (i : Fin g) :=
  (read.pull i).value entry.2

theorem assemble (a : Fin g → K) (data : ∀ i, Reads entry ys (reg.addr i) (reg.low z) (a i)) :
    ∃ read : Circuit.Lookup reg entry z, Addresses ys read ∧ scalars read = a := by
  choose pick facts using data
  exact ⟨⟨pick,fun i => (facts i).2.1⟩,fun i => (facts i).1,funext fun i => (facts i).2.2⟩

theorem rot_size (z : HayateCubic.Point (20+e+1)) :
    ((roundOuter e).point (List.ofFn z)).length = 21 := by
  rw [HayateStack.Layout.length _ _ (by rw [List.length_ofFn];unfold roundOuter;simp;omega),
    List.length_ofFn,roundOuter]
  simp
  omega

theorem key_size (z : HayateCubic.Point (10+e+1)) :
    ((HayateStack.switching e).point (List.ofFn z)).length = 11 := by
  rw [HayateStack.Layout.length _ _ (by rw [List.length_ofFn];unfold HayateStack.switching;simp;omega),
    List.length_ofFn,HayateStack.switching]
  simp
  omega

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
