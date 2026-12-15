module
public import FormalProof4FHE.HasteBoots.WhirHonestProducerRisk

@[expose] public section
/-! The recorded logs need not assert success. A remaining recipe mismatch
has a concrete checked output witnessing the differing chain. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestProducerCompletion
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirFixedAssignment (compiled assignment)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (complete draws)
open WhirHonestChain (Nonces)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean)
open WhirHonestPackageSampler (left right)
open WhirHonestProducerRisk (pool success)
open WhirHonestSampleCompletion (exceptionSet charge)
open WhirHonestGuardedProducer (checked)
open WhirGkrLayout (Chain)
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
    (b : Chain i.c.br i.c.n i.c.m) (d : Chain i.c.ks i.c.n i.c.m)

structure Recorded : Prop where
  template : WhirHonestBaseCircuit.Template (assignment (fixed (build i))) (parent (fixed (build i)) x w aux l h.header)
  result : i.claim.output = WhirPbsRelation.result i.claim
  logged : (OracleProgram.run (generate i.c.d i.c.fuel i.c.attempts i.aux x h
    (commitments (fixed (build i)) x w aux l) b d) (WhirSharedMachine.shared w)).run.2.Sublist
      (history step limit start w).2
  covered : pool x ⊆ cover
  routes : WhirHonestCheckedRoutes.test i.c = true
  sampled : WhirHonestStageHistory.Covered step start i.c.d i.c.fuel limit i.aux x (u := w)

def Mismatch :=
  ∃ out obs, Run w (checked i.c.d i.c.fuel i.c.attempts i.aux x h
    (commitments (fixed (build i)) x w aux l) b d) out obs ∧
    obs.Sublist (history step limit start w).2 ∧ out ≠ output x out.1.2 out.2.2

theorem verified (ok : Recorded step start limit cover aux l i x h b d)
    (positive : 0 < i.c.fuel) (tries : 0 < i.c.attempts)
    (outside : w ∉ exceptionSet step start limit cover i.c.d 1 i.c.fuel) :
    Mismatch step start limit aux l i x h b d ∨ WhirHonestGuardedWriter.Valid aux l i x h := by
  obtain ⟨out,obs,run,seen⟩ := success x step start i.c.d limit i.c.attempts i.c.fuel cover
    i.aux h _ b d positive tries outside ok.covered ok.logged
  by_cases eq : out = output x out.1.2 out.2.2
  · right
    refine ⟨ok.template,ok.result,⟨b,d,out.1.2,out.2.2,obs,?_⟩,ok.routes,
      WhirHonestStageHistory.ready step start i.c.d i.c.fuel limit i.aux x positive
        (fun h => outside (.inr h)) ok.sampled⟩
    rw [eq] at run
    exact run
  · exact .inl ⟨out,obs,run,seen,eq⟩

variable (pr : Digest) (fuel : ℕ) (positive : 0 < fuel)
include positive

theorem grouped (first : FirstOnly l) :
    ∃ exc : Set World, law exc ≤ risk limit 1 cover.card + (limit : ENNReal) * loss fuel ∧
    ∀ world ∉ exc, ∀ (u : Inputs world), u.c.d = pr → 0 < u.c.attempts → u.c.fuel = fuel →
      ∀ (f : Fields u.c.index u.c.k) (v : ℕ → K) (ns : Nonces)
        (bl : Chain u.c.br u.c.n u.c.m) (dr : Chain u.c.ks u.c.n u.c.m),
      let y := choose aux l (build u)
      let c := fixed (build u)
      Recorded step start limit cover aux l u y f bl dr →
      Mismatch step start limit aux l u y f bl dr ∨
      (complete aux l world (compiled (install c y world aux l f)) f.header u.aux
        (br c (left y)) (ks c (right y)) v ns ↔
        draws aux l world (compiled c) f.header u.aux (br c (left y)) (ks c (right y)) v ns ∧
        Clean aux l world (compiled c) u.aux (br c (left y)) (ks c (right y))) := by
  refine ⟨_,charge step start limit cover pr 1 fuel,?_⟩
  intro world outside u hp ha hf f v ns bl dr y c ok
  rw [← hp,← hf] at outside
  exact (verified step start limit cover aux l u y f bl dr ok
    (hf.symm ▸ positive) ha outside).imp_right (WhirHonestGuardedWriter.grouped aux l u f v ns first)

theorem single :
    ∃ exc : Set World, law exc ≤ risk limit 1 cover.card + (limit : ENNReal) * loss fuel ∧
    ∀ world ∉ exc, ∀ (u : Inputs world), u.c.d = pr → 0 < u.c.attempts → u.c.fuel = fuel →
      ∀ (f : Fields u.c.index u.c.k) (v : ℕ → K) (ns : Nonces)
        (bl : Chain u.c.br u.c.n u.c.m) (dr : Chain u.c.ks u.c.n u.c.m),
      let y := choose aux standalone (build u)
      let c := fixed (build u)
      Recorded step start limit cover aux standalone u y f bl dr →
      Mismatch step start limit aux standalone u y f bl dr ∨
      (complete aux standalone world (compiled (install c y world aux standalone f)) f.header u.aux
        (br c (left y)) (ks c (right y)) v ns ↔
        draws aux standalone world (compiled c) f.header u.aux
          (br c (left y)) (ks c (right y)) v ns) := by
  refine ⟨_,charge step start limit cover pr 1 fuel,?_⟩
  intro world outside u hp ha hf f v ns bl dr y c ok
  rw [← hp,← hf] at outside
  exact (verified step start limit cover aux standalone u y f bl dr ok
    (hf.symm ▸ positive) ha outside).imp_right (WhirHonestGuardedWriter.single aux u f v ns)

end
end FormalProof4FHE.HasteBoots.WhirHonestProducerCompletion
