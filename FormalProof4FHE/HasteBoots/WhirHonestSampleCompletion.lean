module
public import FormalProof4FHE.HasteBoots.WhirHonestGuardCompletion
public import FormalProof4FHE.HasteBoots.WhirHonestStageHistory

@[expose] public section
/-! Jointly account for scalar exhaustion and denominator rejection.
Both logs are covered by the same machine, including failed sampling paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion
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
open MeasureTheory
open WhirHonestScalarLoss (loss)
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
  sampled : WhirHonestStageHistory.Covered step start i.c.d i.c.fuel limit i.aux x (u := w)

def exceptionSet (pr : Digest) (attempts fuel : ℕ) :=
  bad step start pr limit attempts cover ∪
    WhirHonestStageHistory.bad step start pr fuel limit

theorem charge (pr : Digest) (attempts fuel : ℕ) :
    law (exceptionSet step start limit cover pr attempts fuel) ≤
      risk limit attempts cover.card + (limit : ENNReal) * loss fuel :=
  (measure_union_le _ _).trans (add_le_add (bound step start pr limit attempts cover)
    (WhirHonestStageHistory.bound step start pr fuel limit))

theorem verified (ok : Recorded step start limit cover aux l i x h)
    (positive : 0 < i.c.fuel)
    (outside : w ∉ exceptionSet step start limit cover i.c.d i.c.attempts i.c.fuel) :
    WhirHonestGuardedWriter.Valid aux l i x h := by
  obtain ⟨b,d,r,s,obs,run,seen⟩ := ok.produced
  exact ⟨ok.template,ok.result,⟨b,d,r,s,obs,
    retained x step start i.c.d limit i.c.attempts cover (fun h => outside (.inl h)) ok.covered run seen⟩,
    ok.routes,WhirHonestStageHistory.ready step start i.c.d i.c.fuel limit i.aux x positive
      (fun h => outside (.inr h)) ok.sampled⟩

variable (pr : Digest) (attempts fuel : ℕ) (positive : 0 < fuel)
include positive

theorem grouped (first : FirstOnly l) :
    ∃ exc : Set World, law exc ≤ risk limit attempts cover.card + (limit : ENNReal) * loss fuel ∧
    ∀ world ∉ exc, ∀ (u : Inputs world), u.c.d = pr → u.c.attempts = attempts → u.c.fuel = fuel →
      ∀ (f : Fields u.c.index u.c.k) (v : ℕ → K) (ns : Nonces),
      let y := choose aux l (build u)
      let c := fixed (build u)
      Recorded step start limit cover aux l u y f →
      (complete aux l world (compiled (install c y world aux l f)) f.header u.aux
        (br c (left y)) (ks c (right y)) v ns ↔
        draws aux l world (compiled c) f.header u.aux (br c (left y)) (ks c (right y)) v ns ∧
        Clean aux l world (compiled c) u.aux (br c (left y)) (ks c (right y))) := by
  refine ⟨_,charge step start limit cover pr attempts fuel,?_⟩
  intro world outside u hp ha hf f v ns y c ok
  rw [← hp,← ha,← hf] at outside
  exact WhirHonestGuardedWriter.grouped aux l u f v ns first
    (verified step start limit cover aux l u y f ok (hf.symm ▸ positive) outside)

theorem single :
    ∃ exc : Set World, law exc ≤ risk limit attempts cover.card + (limit : ENNReal) * loss fuel ∧
    ∀ world ∉ exc, ∀ (u : Inputs world), u.c.d = pr → u.c.attempts = attempts → u.c.fuel = fuel →
      ∀ (f : Fields u.c.index u.c.k) (v : ℕ → K) (ns : Nonces),
      let y := choose aux standalone (build u)
      let c := fixed (build u)
      Recorded step start limit cover aux standalone u y f →
      (complete aux standalone world (compiled (install c y world aux standalone f)) f.header u.aux
        (br c (left y)) (ks c (right y)) v ns ↔
        draws aux standalone world (compiled c) f.header u.aux
          (br c (left y)) (ks c (right y)) v ns) := by
  refine ⟨_,charge step start limit cover pr attempts fuel,?_⟩
  intro world outside u hp ha hf f v ns y c ok
  rw [← hp,← ha,← hf] at outside
  exact WhirHonestGuardedWriter.single aux u f v ns
    (verified step start limit cover aux standalone u y f ok (hf.symm ▸ positive) outside)

end
end FormalProof4FHE.HasteBoots.WhirHonestSampleCompletion
