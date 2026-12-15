module
public import FormalProof4FHE.HasteBoots.WhirHonestCheckedRoutes
public import FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer

@[expose] public section
/-! The package and producer logs give a run of the combined verifier
prefix using the updated registry and the recomputed gate root. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCombinedRun
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan sample)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestCompiledWriter (commitments install trace attached)
open WhirHonestCompiledPackage (parent)
open WhirHonestCommitPlan (Fields)
open WhirHonestProducerPair (output branches)
open WhirHonestGuardedProducer (checked exact_run)
open WhirHonestCheckedRoutes (test routes)
open WhirHonestLoop (Run)
open WhirRootRegistration (packets)
open WhirGkrLayout (Chain)
open WhirDeltaExecution (Built)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (w : World) (y : InputPlan u)

theorem execute (h : Fields u.base.index u.base.k)
    (b : Chain u.base.br u.base.n u.base.m) (d : Chain u.base.ks u.base.n u.base.m)
    {r s : Built} {obs : List Observation}
    (run : Run w (checked u.base.d u.base.fuel u.base.attempts u.aux y h
      (commitments u y w aux l) b d) (output y r s) obs)
    (route : test u.base = true)
    (stage : ∃ log, Run w (sample u y) (packets u.base.reg (parent u y w aux l h.header)) log) :
    ∃ log, Run w (WhirHonestCombined.program (install u y w aux l h))
      (parent u y w aux l h.header,h.body) log := by
  have generated := ((exact_run _ _ _ _ _ _ _ _ _ _).mp run).1
  have eq := attached u y w aux l h r s
  have ok : WhirHonestCompiledGkr.Generated (install u y w aux l h) y w
      (trace u y w aux l h r s) := by
    refine ⟨True.intro,branches u.base.d u.base.fuel u.base.attempts u.aux y h
      (commitments u y w aux l) b d generated,routes y route,?_⟩
    rw [eq]
    exact stage
  obtain ⟨log,prog⟩ := WhirHonestCompiledGkr.executed _ _ _ _ ok
  rw [eq] at prog
  exact ⟨log,WhirHonestPackageRun.replay (install u y w aux l h) y prog⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCombinedRun
