module
public import FormalProof4FHE.HasteBoots.WhirHonestGuardBudget

@[expose] public section
/-! Outside one shared ROM event, the original recorded producer run
suffices for compiled completeness. The machine, profile, attempt
budget and candidate cover are fixed before selecting the world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirFixedAssignment (compiled assignment)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (complete draws)
open WhirHonestChain (Nonces)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean)
open WhirHonestPackageSampler (left right)
open WhirHonestGuardRisk (pool retained)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestPaddingRisk (bad bound)
open WhirHonestRetryRisk (risk)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirHonestCompiledFields (br ks)
open WhirHonestLoop (Run)
open WhirHonestCommitPlan (Fields)
open WhirHonestProducerPair (generate output)
open WhirHonestCompiledPackage (parent)
open WhirHonestCompiledWriter (install commitments)
open WhirHonestReaderSetup (fixed Plan)
open WhirHonestEncodedSetup (Inputs build)
open WhirHonestRecipeSelection (FirstOnly choose selected)
open WhirHonestStageRegistry (Ready)
noncomputable section

variable {M A : Type} (step : M → OracleMachine.Command M A) (start : M)
    (limit : ℕ) (cover : Pool)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    {w : World} (i : Inputs w) (x : Plan (build i).c w) (h : Fields i.c.index i.c.k)

structure Recorded : Prop where
  template : WhirHonestBaseCircuit.Template (assignment (fixed (build i))) (parent (fixed (build i)) x w aux l h.header)
  result : i.claim.output = WhirPbsRelation.result i.claim
  produced : ∃ b d r s obs, Run w (generate i.c.d i.c.fuel i.c.attempts i.aux x h
    (commitments (fixed (build i)) x w aux l) b d) (output x r s) obs ∧
    obs.Sublist (history step limit start w).2
  covered : pool x ⊆ cover
  routes : WhirHonestCheckedRoutes.test i.c = true
  ready : Ready i.c.d i.c.fuel i.aux w x

theorem verified (ok : Recorded step start limit cover aux l i x h)
    (outside : w ∉ bad step start i.c.d limit i.c.attempts cover) :
    WhirHonestGuardedWriter.Valid aux l i x h := by
  obtain ⟨b,d,r,s,obs,run,seen⟩ := ok.produced
  exact ⟨ok.template,ok.result,⟨b,d,r,s,obs,
    retained x step start i.c.d limit i.c.attempts cover outside ok.covered run seen⟩,
    ok.routes,ok.ready⟩

variable (pr : Digest) (attempts : ℕ)

theorem grouped (first : FirstOnly l) :
    ∃ exc : Set World, law exc ≤ risk limit attempts cover.card ∧
    ∀ world ∉ exc, ∀ (u : Inputs world), u.c.d = pr → u.c.attempts = attempts →
      ∀ (f : Fields u.c.index u.c.k) (v : ℕ → K) (ns : Nonces),
      let y := choose aux l (build u)
      let c := fixed (build u)
      Recorded step start limit cover aux l u y f →
      (complete aux l world (compiled (install c y world aux l f)) f.header u.aux
        (br c (left y)) (ks c (right y)) v ns ↔
        draws aux l world (compiled c) f.header u.aux (br c (left y)) (ks c (right y)) v ns ∧
        Clean aux l world (compiled c) u.aux (br c (left y)) (ks c (right y))) := by
  refine ⟨_,bound step start pr limit attempts cover,?_⟩
  intro world outside u hp ha f v ns y c ok
  rw [← hp,← ha] at outside
  exact WhirHonestGuardedWriter.grouped aux l u f v ns first
    (verified step start limit cover aux l u y f ok outside)

theorem single :
    ∃ exc : Set World, law exc ≤ risk limit attempts cover.card ∧
    ∀ world ∉ exc, ∀ (u : Inputs world), u.c.d = pr → u.c.attempts = attempts →
      ∀ (f : Fields u.c.index u.c.k) (v : ℕ → K) (ns : Nonces),
      let y := choose aux standalone (build u)
      let c := fixed (build u)
      Recorded step start limit cover aux standalone u y f →
      (complete aux standalone world (compiled (install c y world aux standalone f)) f.header u.aux
        (br c (left y)) (ks c (right y)) v ns ↔
        draws aux standalone world (compiled c) f.header u.aux
          (br c (left y)) (ks c (right y)) v ns) := by
  refine ⟨_,bound step start pr limit attempts cover,?_⟩
  intro world outside u hp ha f v ns y c ok
  rw [← hp,← ha] at outside
  exact WhirHonestGuardedWriter.single aux u f v ns
    (verified step start limit cover aux standalone u y f ok outside)

end
end FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion
