module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyBlock

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyMix
open WhirCosetFold (Block fold)
open WhirCosetEvaluation (fold_mix inverses)
open WhirGroupSlots (Row Blocks)
open WhirMultiProof (Raw extValue)
open WhirOpeningRows (Flat lift lanes folded maskFold folded_mask value)
open WhirInstanceFrame (snoc weighted)
open WhirGoldFour (K)
noncomputable section

def mixedBlock (eta : K) (rows : Row → Fin 4 → Raw) (mask : Fin 4 → Fin 4 → Raw)
    (j : Fin 4) : K :=
  weighted (fun i => lift (rows i j)) eta + eta^4 * extValue (fun i => mask i j)

/-- Fold the four row contributions and the mask in one traversal.
The registered verifier specifies a separate fold of each source. -/
theorem oneFold (w eta : K) (alpha : Fin 2 → K) (b : Blocks) (m : Flat) (l : Fin (2^15)) :
    fold (inverses w 2 l) 2 (mixedBlock eta (fun i => b i l.val) (lanes m l.val)) alpha =
      value w eta alpha b m l := by
  let v : Fin 5 → Fin 4 → K := Fin.snoc (fun i j => lift (b i l.val j))
    (fun j => extValue (fun i => lanes m l.val i j))
  have mix := fold_mix (m := 5) (inverses w 2 l) 2 v alpha eta
  have raw (j : Fin 4) : (fun i => v i j) = Fin.snoc (fun i => lift (b i l.val j))
      (extValue (fun i => lanes m l.val i j)) := by
    funext i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp only [v,Fin.snoc_last]
    · simp only [v,Fin.snoc_castSucc]
  simp only [raw,snoc] at mix
  apply mix.trans
  have out : (fun i => fold (inverses w 2 l) 2 (v i) alpha) =
      Fin.snoc (fun i => folded w alpha l (b i l.val)) (maskFold w alpha m l) := by
    funext i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [show v (Fin.last 4) = _ from Fin.snoc_last _ _]
      exact folded_mask w alpha m l
    · rw [show v a.castSucc = _ from Fin.snoc_castSucc _ _ _]
      rw [Fin.snoc_castSucc]
      rfl
  rw [out,snoc]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyMix
