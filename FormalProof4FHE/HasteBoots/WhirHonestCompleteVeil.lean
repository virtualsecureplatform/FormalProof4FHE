module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteColumns
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteQuotient

@[expose] public section
/-! Use the generated quotient and bound group openings at the transcript-selected indices. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteVeil
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirLiftCache (Groups)
open WhirHonestCompleteColumns (Data columns tree Bound accepted)
open WhirHonestCompleteQuotient (encoded values verified)
open WhirHonestSiblings (Shape)
open WhirVeilWire (Proof points message blocks)
open WhirHonestPrepare (success ensure_iff)
open WhirForkExecution (scalar Passed)
open WhirProofRounds (Reply exchange)
noncomputable section

variable {g r : ℕ} (G : Groups g r) (src : Data G) (w : World) (ctx pr : Digest)
    (fuel : ℕ) (tail : Fin 228 → K) (key before : Input)

def evaluations : Proof key := fun i => values tail key (i.castLE (WhirVeilWire.cap key))

def challenge := scalar pr fuel WhirVeilBatch.tag
  (before ++ message key (evaluations tail key) (encoded tail key))

theorem batch (a : Input × K) (ok : Bound G src w) (shape : Shape 19 (blocks key))
    (draw : answer (challenge pr fuel tail key before) w = some a)
    (nz : ∀ i, a.2 - points key i ≠ 0) :
    answer (WhirMainChecks.batch pr fuel G (columns G src w ctx key) ctx (tree G src w ctx)
      key before tail (evaluations tail key) (encoded tail key)) w = some a := by
  rw [WhirMainChecks.batch,success]
  refine ⟨(),accepted G src w ctx key ok shape,?_⟩
  rw [success]
  refine ⟨a,draw,?_⟩
  rw [ensure_iff]
  exact ⟨verified _ _ _ nz,rfl⟩

theorem indices {bits : ℕ} {msg : WhirProofRounds.Message} {pre : Input} {o : Reply}
    (hit : answer (exchange pr 0 fuel 19 106 bits msg pre) w = some o) :
    blocks o.queries.post.input = o.queries.unique := by
  have pass : Passed w _ (exchange pr 0 fuel 19 106 bits msg pre) o := ⟨hit,List.Sublist.refl _⟩
  obtain ⟨_,_,h⟩ := WhirForkExecution.split pass
  obtain ⟨q,draw,h⟩ := WhirForkExecution.split h
  obtain ⟨_,_,ret⟩ := WhirForkExecution.split h
  rw [← WhirForkExecution.returned ret]
  exact (WhirVeilWire.sampled draw).trans
    (congrArg (fun l : List ℕ => l.mergeSort.dedup) (WhirProofRounds.drawn draw).2.2.2.1.symm)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteVeil
