module
public import FormalProof4FHE.HasteBoots.WhirCausalFold
import all FormalProof4FHE.HasteBoots.WhirCausalFold
public import FormalProof4FHE.HasteBoots.WhirPooledScalar

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledFold
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofLoop (execute post Record challenges Word)
open WhirPublicRounds (Poly frame)
open WhirForkExecution (Passed split returned sampled)
open WhirSharedMachine (history shared)
open WhirSharedSumcheck (alphaTag etaTag)
open WhirPriorScalars (View Request rate Ready back stop)
open WhirKeyCache (Decoded Selectors decode Stable)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirAgreement (Cube reduce Line tensorBad layerBad base delta)
open WhirFoldTransfer (Frame Draws vertices sample)
open WhirCosetEvaluation (domain inverses)
open WhirAlphaPlan (plan width size reads earlier)
open WhirRowReplay (stride)
open WhirNonceLocator (Locator Correct)
open WhirOodBinding (Config)
open scoped Classical
open WhirCausalFold
open WhirPooledVolume (volume)
noncomputable section

variable {S R : Type} {n r b k d t g E : ℕ} (pr ctx : Digest) (sel : Selectors)
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (requests : Fin r → Request)

theorem sequential {I : Type} {C : I → Submodule K (Fin n → K)}
    (read : Input → Decoded → View r → Frame n) (line : Line C E) :
    ∃ exc : Set World, law exc ≤ volume step start q * ((E : ENNReal) / WhirParameters.goldExt4Size) ∧
      ∀ u ∉ exc, Stable step start q pr ctx sel u → ∀ h f α,
        Draws pr requests (localRead pr ctx sel read (cache step start q u)) u
          (history step q start u).2 h f α → α ∉ tensorBad C h f := by
  obtain ⟨exc,sz,good⟩ := WhirPooledScalar.decoded step start q pr ctx sel alphaTag requests
    (fun xs v a => layerBad C (base (read xs v a).2) (delta (read xs v a).2)) E
    (fun _ _ _ => WhirAgreement.layer_bound line _ _)
  refine ⟨exc,sz,?_⟩
  intro u outside stable h
  induction h with
  | zero =>
    intro f α _ hit
    obtain ⟨i,hi,j,miss⟩ := (Finset.mem_filter.mp hit).2
    have eq : j = Fin.elim0 := by funext l; exact Fin.elim0 l
    rw [eq] at miss
    exact miss hi
  | succ h ih =>
    intro f α draws hit
    rw [Draws] at draws
    obtain ⟨pre,post,v,ready,same,done,rest⟩ := draws
    have clean := good u outside stable pre post _ done v ready
    unfold localRead at same
    rw [same] at clean
    exact ih _ _ rest (WhirAgreement.descend C f α hit clean)

variable (cfg : Config b k d t g)

theorem adaptive (read : Input → Decoded → View r → Frame (2^b)) :
    ∃ exc : Set World, law exc ≤ volume step start q * (1 / 2^189) ∧
    ∀ u ∉ exc, Stable step start q pr ctx sel u → ∀ (v : Word b k) (α : Fin k → K),
      Draws pr requests (localRead pr ctx sel read (cache step start q u)) u
        (history step q start u).2 k (vertices (inverses cfg.w k) v) α →
        Recovers cfg v α := by
  have width : b+k ≤ 64 := cfg.params.2.1.trans (by decide)
  have pos := cfg.params.1
  have two := WhirGoldFour.two
  have full : Function.Injective (domain cfg.w (b+k)) := by
    simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0)
      (w := cfg.w) two width pos cfg.half
  have line := WhirOrdinary.gold_line cfg.cert _ full cfg.check.1 cfg.check.2.1
    cfg.check.2.2.1 cfg.check.2.2.2
  have lo := (WhirClassicalRounds.numeric cfg.cert).1.1
  have ap : 0 < cfg.cert.A := lt_of_lt_of_le (by positivity) lo
  have bound := WhirFoldTransfer.compressed width cfg.half full
    (WhirCosetEvaluation.injective two width pos cfg.half)
    (WhirFoldTransfer.needed lo) ((WhirFoldTransfer.blocks_iff ap).mp le_rfl) line
  obtain ⟨exc,sz,good⟩ := WhirPooledFold.sequential pr ctx sel step start q requests read bound
  refine ⟨exc,sz.trans (mul_le_mul_of_nonneg_left (by
    simpa [WhirPriorScalars.rate] using (WhirFoldTransfer.rate_bound 1 cfg.params.2.1)) bot_le),?_⟩
  intro u outside stable v α draws target hit
  exact WhirFoldTransfer.extract two width pos cfg.half
    (WhirFoldTransfer.needed lo) v α (good u outside stable k _ _ draws) target
    ((WhirFoldTransfer.blocks_iff ap).mpr hit)

variable (round : ℕ)

variable {N : ℕ} (loc : Locator N) (offset : ℕ) (get : Decoded → K → Word b k)

theorem block :
    ∃ exc : Set World, law exc ≤ volume step start q * (1 / 2^189) ∧
      ∀ u ∉ exc, Stable step start q pr ctx sel u → u ∉ WhirTotalView.bad →
      ∀ fuel msg pre sigma out word,
        Passed u (history step q start u).2 (execute pr round fuel k msg 0 pre sigma) out →
        Correct loc pre →
        Fits pr ctx sel round loc offset get (cache step start q u) u pre word →
        Recovers cfg word (challenges out) := by
  obtain ⟨e,sz,ok⟩ := WhirPooledFold.adaptive pr ctx sel step start q (schedule pr round loc offset k)
    cfg (reader pr round loc get cfg.w)
  refine ⟨e,sz,?_⟩
  intro u out stable good fuel msg pre sigma recs word run found fit
  exact ok u out stable word _ (stage pr ctx sel round loc offset get cfg.w good run found fit)

end
end FormalProof4FHE.HasteBoots.WhirPooledFold
