module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteVeil

@[expose] public section
/-! Relate opened coefficients to the main initial state and its folded evaluations. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteSource
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (dot folds State)
open WhirMainInner (Batch initial corrected deep)
open WhirOodBinding (put)
open WhirMainFold (Edge)
open WhirCosetEvaluation (value domain exact_fold)
open WhirVeilWire (blocks response cell index agrees)
open WhirHonestCompleteVeil (evaluations)
open WhirHonestCompleteQuotient (read)
noncomputable section

variable (v : Batch) (a : ℕ → K)

structure Claims : Prop where
  weighted : dot (2^18) a v.weights = v.row.2.1
  evals : ∀ i, value 18 a (v.alpha i) = deep v i

theorem correct (h : Claims v a) : (put (initial v) a).Correct := by
  change dot (2^18) a (fun i => v.weights i +
      (v.first * WhirBooleanRows.table (v.alpha 0) 18 i +
       v.second * WhirBooleanRows.table (v.alpha 1) 18 i)) =
    v.row.2.1 + v.first * deep v 0 + v.second * deep v 1
  rw [← h.weighted,← h.evals,← h.evals]
  unfold value dot
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

variable {S R : Type} {q g : ℕ} (edge : Edge S R q 19 1 17 106 g)

def Code := ∀ i, corrected v i = value 18 a (domain edge.w 20 i)

theorem fold (code : Code v a edge) (key : Input)
    (raw : Fin (blocks key).length → Fin 2 → K)
    (auth : ∀ i j, raw i j = v.row.1 (cell key (index key i j)))
    (alpha : Fin 1 → K) (j : Fin (2^19)) (mem : j.val ∈ blocks key) :
    response key raw (evaluations v.tail key) edge.w alpha j =
      value 17 (folds (List.ofFn alpha) a) (domain (edge.w^(2^1)) 19 j) := by
  rw [← agrees key raw (evaluations v.tail key) edge.w alpha v auth
    (fun i => (read v.tail key i).symm) j mem]
  have eq (i : Fin 2) : corrected v (WhirFoldTransfer.layout 19 1 (j,i)) =
      value 18 a (domain edge.w 20 (WhirCosetEvaluation.addr (k := 1) j i)) := by
    rw [WhirFoldTransfer.address,code]
  simp only [eq]
  exact exact_fold WhirGoldFour.two (by decide) edge.half j 17 a alpha

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteSource
