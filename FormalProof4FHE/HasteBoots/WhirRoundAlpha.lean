module
public import FormalProof4FHE.HasteBoots.WhirRoundUnpack

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundAlpha
open InputIndexedOracle MeasureTheory
open NativeRootMessage (Digest)
open WhirRoundFold (bits lanesLog degreeLog root passing dimensions half)
open WhirRoundBinding (word data)
open WhirRoundTerminal (claim)
open WhirRoundProximity (certificate full geometry threshold minimum recovered sample_eq)
open WhirGoldFour (K two)
open WhirFoldTransfer (vertices)
open WhirCosetEvaluation (domain inverses)
open WhirAgreement (Cube tensorBad layerBad base delta descend)
open WhirRowSearch (streamKey)
open WhirSharedSumcheck (alphaTag)
open WhirSharedMachine (history shared)
open WhirMerkleCache (cache)
open WhirRoundUnpack (tree)
open scoped Classical
noncomputable section

theorem single {I W F : Type} [Field F] [Fintype F] [AddCommGroup W] [Module F W] (C : I → Submodule F W)
    (f : Cube 1 → W) (α : Fin 1 → F)
    (ok : ¬ layerBad C (base f) (delta f) (α 0)) :
    α ∉ tensorBad C 1 f := by
  intro hit
  obtain ⟨i,hi,j,miss⟩ := (Finset.mem_filter.mp (descend C (h := 0) f α hit ok)).2
  have eq : j = Fin.elim0 := by funext l; exact Fin.elim0 l
  rw [eq] at miss
  exact miss hi

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)
    (prev pr ctx : Digest)

set_option maxRecDepth 4096 in
/-- At the first alpha stream read the prefix fixes the tree. Protect its
cached word through the final log, uniformly over all later targets. -/
theorem recover :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^189) + WhirCacheAgreement.risk q ∧
    ∀ u ∉ exc, ∀ pre post (α : Fin 1 → K) (target : ℕ → K),
      let y := data (claim ⟨ctx,tree prev pre,α⟩ target) (cache step start q u)
      WhirGamma.completed pr alphaTag pre post (α 0) (shared u) (history step q start u).2 →
      minimum 3 ≤ (passing 3 y).card → recovered 3 y := by
  obtain ⟨agr,c,check,eq⟩ := certificate 3
  have line := WhirOrdinary.gold_line c _ (full 3) check.1 check.2.1 check.2.2.1 check.2.2.2
  rw [eq] at line
  have lo := (geometry 3).2.1
  have pos : 0 < threshold 3 := lt_of_lt_of_le (by positivity) lo
  have small := WhirCosetEvaluation.injective two (dimensions 3).2.1 (dimensions 3).1 (half 3)
  have compressed := WhirFoldTransfer.compressed (dimensions 3).2.1 (half 3) (full 3)
    small (WhirFoldTransfer.needed lo) ((WhirFoldTransfer.blocks_iff pos).mp le_rfl) line
  let C := WhirAgreement.code (domain (root 3 ^ (2^lanesLog 3)) (bits 3))
    (2^degreeLog 3-1) (minimum 3)
  let bad := fun pre old (_ : WhirPriorScalars.View 0) =>
    let f : Cube (0+1) → Fin (2^bits 3) → K :=
      vertices (inverses (root 3) (lanesLog 3)) (word (.extension 3 ctx (tree prev pre)) old)
    layerBad C (base f) (delta f)
  obtain ⟨e,se,good⟩ := WhirStoppedCache.charge step start q pr alphaTag
    (Fin.elim0 : Fin 0 → WhirPriorScalars.Request) bad _
    (fun _ _ _ => WhirAgreement.layer_bound compressed _ _)
  let find := fun x => tree prev (Function.invFun (streamKey pr alphaTag) x)
  obtain ⟨d,sd,held⟩ := WhirRoundReceipt.protect step start q find (bits 3) (by decide)
  refine ⟨e ∪ d,(measure_union_le _ _).trans
    (add_le_add (se.trans (WhirFoldTransfer.rate_bound q (geometry 3).1)) sd),?_⟩
  intro u outside pre post α target y done many
  have safe := held u (fun h => outside (.inr h)) _
    (WhirGamma.completed_observed step start pr q done).1
  simp only [find,Function.leftInverse_invFun (WhirRowSearch.injective pr alphaTag) pre] at safe
  have same := WhirRoundBinding.same (.extension 3 ctx (tree prev pre))
    (WhirCacheAgreement.extends_final step start q (streamKey pr alphaTag pre) u)
    ⟨safe.unique,safe.stable⟩
  have clean := good u (fun h => outside (.inl h)) pre post _ done Fin.elim0 (fun i => Fin.elim0 i)
  dsimp only [bad] at clean
  rw [same] at clean
  have avoid := single C (vertices (inverses (root 3) (lanesLog 3))
    (word (.extension 3 ctx (tree prev pre)) (cache step start q u))) α clean
  have source : y.blocks = word (.extension 3 ctx (tree prev pre)) (cache step start q u) := by
    dsimp only [y,data,claim]
  rw [← source] at avoid
  have h := WhirFoldTransfer.extract two (dimensions 3).2.1 (dimensions 3).1 (half 3)
    (WhirFoldTransfer.needed lo) y.blocks y.challenge avoid y.target
    (by rw [sample_eq]; exact many)
  obtain ⟨a,yes,ag⟩ := h
  rw [sample_eq] at ag
  exact ⟨(WhirFoldTransfer.blocks_iff pos).mp many,a,yes,ag,
    fun b hb => WhirRoundProximity.unique 3 y many a b ag hb⟩

end
end FormalProof4FHE.HasteBoots.WhirRoundAlpha
