module
public import FormalProof4FHE.HasteBoots.WhirHonestInitial

@[expose] public section
/-! Derive the first verifier response from the same row whose
weighted sum was checked against the matrix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestResponse
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroupSlots (Row Table)
open WhirCosetEvaluation (value value_mix fold_mix exact_fold domain inverses)
open WhirCosetFold (fold)
open WhirHonestSource (Rows Index point blocks mask cell masked)
open WhirHonestInitial (sources mixed)
open WhirOpeningRows (lift lanes folded folded_mask maskFold)
open WhirHonestBase (opening read_mask)
open WhirProofLoop (Output challenges)
open WhirHonestShift (claimed)
noncomputable section

variable (omega : K) (half : omega^(2^16) = -1) (a : Rows) (m : ℕ → K)
    (eta : K) (o : Output 2) (i : Index)

theorem full :
    WhirOpeningRows.value omega eta (challenges o.trace) (blocks omega a half) (mask omega m) i =
      value 13 (claimed (mixed a m eta) o) (domain (omega^(2^2)) 15 i) := by
  let v := fun (r : Fin 5) (j : Fin (2^2)) => value 15 (sources a m r) (point omega i j)
  let xs := inverses omega 2 i
  let alpha := challenges o.trace
  have eq : (fun r => fold xs 2 (v r) alpha) =
      Fin.snoc (fun r => folded omega alpha i (blocks omega a half r i.val))
        (maskFold omega alpha (mask omega m) i) := by
    funext r
    refine Fin.lastCases ?_ (fun u => ?_) r
    · rw [Fin.snoc_last,← folded_mask]
      simp only [v,sources,Fin.snoc_last,masked]
      rfl
    · rw [Fin.snoc_castSucc]
      simp only [v,sources,Fin.snoc_castSucc,folded,cell]
      rfl
  have mix := fold_mix xs 2 v alpha eta
  rw [eq,WhirInstanceFrame.snoc] at mix
  refine mix.symm.trans ?_
  have eval (j : Fin (2^2)) :
      WhirAuxLinear.combine (fun r => v r j) eta =
        value 15 (mixed a m eta) (point omega i j) :=
    (value_mix 15 (sources a m) (point omega i j) eta).symm
  simp only [eval]
  exact exact_fold WhirGoldFour.two (by decide) half i 13 (mixed a m eta) alpha

variable (w : World) (ctx : Digest) (tab : Table)

theorem sampled (shape : WhirHonestSiblings.Shape 15 o.reply.queries.unique)
    (hit : i.val ∈ o.reply.queries.unique) :
    let js := o.reply.queries.unique
    let op := opening w ctx tab (blocks omega a half) (mask omega m) js
    WhirOpeningRows.value omega eta (challenges o.trace) (op.blocks js) (op.mask js) i =
      value 13 (claimed (mixed a m eta) o) (domain (omega^(2^2)) 15 i) := by
  let js := o.reply.queries.unique
  let op := opening w ctx tab (blocks omega a half) (mask omega m) js
  have row (r : Row) : op.blocks js r i.val = blocks omega a half r i.val :=
    WhirHonestQueries.lookup (blocks omega a half r) 0 shape hit
  have lane : lanes (op.mask js) i.val = lanes (mask omega m) i.val :=
    read_mask w ctx tab (blocks omega a half) (mask omega m) js shape i.val hit
  change WhirOpeningRows.value omega eta (challenges o.trace) (op.blocks js) (op.mask js) i = _
  rw [← full omega half a m eta o i]
  simp only [WhirOpeningRows.value,row,maskFold,lane]

end
end FormalProof4FHE.HasteBoots.WhirHonestResponse
