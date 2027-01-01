module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalSlot

@[expose] public section
/-! Recover the stored column and its checked parent directly from the single-query stage. -/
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
    {v : Vec Raw} {x : Fin r}
open HayateDeferredStages (forTable original physical)
open HayateDeferredLayout (empty)

def firstRow (u : HayateDeferredLayout.Source p) (s : HayateDeferredStages.Slot u) (idx : ℕ) :=
  sub (sub (physical u s) idx) 0

def answer (u : HayateDeferredLayout.Source p) (s : HayateDeferredStages.Slot u) (idx : ℕ) :=
  sub (sub (original u s) idx) 0

theorem payload (ok : Compatible p ys) (h : HayateDeferredStages.Valid u lift)
    (found : Found (h.stage s) idx i)
    (query : (queries u s).val = [q]) (plain : (ntt u s).isSome = false)
    (form : Broadcast q xs) (min : 4 ≤ d) (size : d ≤ xs.length) :
    ∃ t : Fin p.count, p.layout.rows t = p.layout.rows i ∧
      HayateDeferredLayout.Values (forTable u t) (p.layout.rows t) q
        (firstRow u s idx) (answer u s idx) ∧
      ∀ j : Fin (p.layout.rows i), Reads ((stages u h).entry d) ys (p.global i j)
        (xs.take d) (row (firstRow u s idx) j.val) := by
  obtain ⟨a,rfl,same,sz⟩ := found
  obtain ⟨sent,_,check⟩ := column_read u s (h.stage s) a
  have good := check.valid ⟨0,(h.stage s).asked⟩
  have q0 : (queries u s).val[0]? = some q := by rw [query]; rfl
  have fact : (queries u s).val[0]'(h.stage s).asked = q :=
    Option.some.inj ((List.getElem?_eq_getElem (h.stage s).asked).symm.trans q0)
  simp only [fact] at good
  refine ⟨_,sz,good,?_⟩
  have len : 0 < (sub (physical u s) a.val).val.length :=
    (h.stage s).asked.trans_eq check.rows.symm
  have values : (column u s (h.stage s) a).values[0]? = some (firstRow u s a.val) := by
    change (sub (physical u s) a.val).val[0]? =
      some (item (sub (physical u s) a.val) 0 empty)
    rw [HayateDeferredLayout.at_index _ _ _ len,List.getElem?_eq_getElem len]
  intro j
  exact reads _ (at_stage u h s) (carries ok sent values same sz j) q0 plain form min size

end Physical

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
