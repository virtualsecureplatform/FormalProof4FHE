module
public import FormalProof4FHE.HasteBoots.WhirCausalOod
import all FormalProof4FHE.HasteBoots.WhirCausalOod
public import FormalProof4FHE.HasteBoots.WhirPooledScalar

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledPoint
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOodBinding (Root Config clash pointTag select polynomial)
open WhirCandidateLedger (Candidate)
open WhirMultiProof (Cache extWord)
open WhirSharedMachine (shared history)
open WhirMerkleCache (cache)
open WhirCacheAgreement (risk)
open WhirPriorScalars (rate)
open WhirRowSearch (streamKey)
open WhirRootReader (digest)
open WhirCosetEvaluation (domain)
open LiftWhirAndGkr (bjListSize)
open scoped Classical
open WhirCausalOod
open WhirPooledVolume (volume)
noncomputable section

variable {b k d t g : ℕ}
variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (round : ℕ) (cfg : Config b k d t g)

theorem unique (width : b ≤ 15) :
    ∃ exc : Set World, law exc ≤ risk q + volume step start q * ((cap b k (d+k) : ENNReal) / WhirParameters.goldExt4Size) ∧
      ∀ u ∉ exc, Bound step start q pr ctx round cfg u := by
  let find := fun x => digest (Function.invFun (streamKey pr pointTag) x)
  obtain ⟨e,se,he⟩ := WhirKeyCache.protect step start q find b width
  obtain ⟨f,sf,hf⟩ := WhirPooledScalar.charge step start q pr pointTag
    (Fin.elim0 : Fin 0 → WhirPriorScalars.Request)
    (fun xs c _ => clash (d+k) (root ctx round cfg c xs).book)
    (cap b k (d+k)) (fun xs c _ => collision (root ctx round cfg c xs))
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro u out xs post z done
  have safe := he u (fun h => out (.inl h)) _
    (WhirGamma.completed_observed step start pr q done).1
  simp only [find,Function.leftInverse_invFun (WhirRowSearch.injective pr pointTag) xs] at safe
  have same := WhirKeyCache.extension ctx
    (WhirCacheAgreement.extends_final step start q _ u) safe (round+1) k
  unfold root
  rw [← same]
  exact binds (hf u (fun h => out (.inr h)) xs post z done Fin.elim0 (fun i => Fin.elim0 i))

def price (q : ℕ) (v : ENNReal) :=
  (risk q + v * ((cap 13 3 13 : ENNReal) / WhirParameters.goldExt4Size)) +
  ((risk q + v * ((cap 12 3 10 : ENNReal) / WhirParameters.goldExt4Size)) + (risk q + v * ((cap 13 1 7 : ENNReal) / WhirParameters.goldExt4Size)))

open WhirProofLoop (Stage Output roundProgram Proof)
open WhirForkExecution (Passed Check split returned sampled)
open WhirOodBinding (Edge Auxiliary)
open WhirSharedSumcheck (State)
open WhirContinuation (Trace)

variable (aux : Auxiliary S R q g)
theorem continuation :
    ∃ exc : Set World, law exc ≤ price q (volume step start q) ∧ ∀ w ∉ exc,
      ∀ fuel i data beta eta pre p tab tr,
        Passed w (history step q start w).2
          (WhirContinuation.program aux fuel i data beta eta pre p tab) tr →
        Checks q ctx aux (cache step start q w) p tr := by
  obtain ⟨e,se,he⟩ := WhirPooledPoint.unique step start q aux.first.profile ctx 0 aux.second.toConfig (by decide)
  obtain ⟨f,sf,hf⟩ := WhirPooledPoint.unique step start q aux.second.profile ctx 1 aux.third.toConfig (by decide)
  obtain ⟨g,sg,hg⟩ := WhirPooledPoint.unique step start q aux.third.profile ctx 2 aux.last (by decide)
  refine ⟨e ∪ (f ∪ g),(measure_union_le _ _).trans
    (add_le_add se ((measure_union_le _ _).trans (add_le_add sf sg))),?_⟩
  intro w out fuel i data beta eta pre p tab tr ok
  obtain ⟨x,hx,rest⟩ := split ok
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨z,hz,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  exact ⟨round_ok step start q ctx 0 _ (he w (fun h => out (.inl h))) hx,
    round_ok step start q ctx 1 _ (hf w (fun h => out (.inr (.inl h)))) hy,
    round_ok step start q ctx 2 _ (hg w (fun h => out (.inr (.inr h)))) hz⟩

end
end FormalProof4FHE.HasteBoots.WhirPooledPoint
