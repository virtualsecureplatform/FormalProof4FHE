module
public import FormalProof4FHE.HasteBoots.WhirHonestRootSchedule
public import FormalProof4FHE.HasteBoots.WhirHonestJointHistory

@[expose] public section
/-! Joint success for a fixed compiled assignment with digest-indexed
recipes and seeds. The commitment schedule and both logs are derived. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFixedSampling
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (run)
open WhirSharedMachine (shared)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestParent (digest)
open WhirHonestFourRoots (Roots budget)
open WhirHonestRootSchedule (pick chosen root exact_run)
open WhirHonestCompiledFields (br ks)
open WhirHonestCompiledWriter (commitments)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (left right)
open WhirGkrLayout (Chain)
open WhirHonestJointHistory (Job selected Complete limit)
open WhirHonestPaddingCandidates (Pool)
open WhirHonestProducerRisk (pool)
open WhirHonestRetryRisk (risk)
open WhirHonestScalarLoss (loss)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k)
    (b : Roots → Chain u.base.br u.base.n u.base.m)
    (d : Roots → Chain u.base.ks u.base.n u.base.m)

abbrev Task := Job u.base.l u.base.z u.base.br u.base.ks u.base.n u.base.m u.base.k u.base.index

def bl (r : Digest) := br u (left (recipes r))
def dr (r : Digest) := ks u (right (recipes r))

def build (v : Roots) : Task u :=
  ⟨u.aux,recipes (v 0),fields v,v,b v,d v⟩

def program := OracleProgram.bind (pick aux l (compiled u) u.aux (bl u recipes) (dr u recipes))
  fun v => .pure (build u recipes fields b d v)

def actual (w : World) : Task u :=
  let x := recipes (digest aux l w (compiled u) u.aux 0 0)
  let v := commitments u x w aux l
  ⟨u.aux,x,fields v,v,b v,d v⟩

private theorem map_job (p : OracleProgram.Program Roots) (v : Roots) (cost : ℕ) (w : World)
    (ok : (run p (shared w)).run.1 = v ∧ (run p (shared w)).run.2.length = cost) :
    let prog := OracleProgram.bind p fun rs => .pure (build u recipes fields b d rs)
    selected prog w = build u recipes fields b d v ∧
    (run prog (shared w)).run.2.length = cost := by
  intro prog
  unfold prog selected
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,ok.1,ok.2,List.length_append,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.length_nil,Nat.add_zero,
    and_self]

theorem selected_job (ok : FirstOnly l) (w : World) :
    selected (program aux l u recipes fields b d) w = actual aux l u recipes fields b d w ∧
    (run (program aux l u recipes fields b d) (shared w)).run.2.length = budget l := by
  have h := exact_run aux l (compiled u) u.aux (bl u recipes) (dr u recipes) w ok
  have m := map_job u recipes fields b d _ _ _ w h
  refine ⟨m.1.trans ?_,m.2⟩
  unfold build
  rw [root aux l (compiled u) u.aux (bl u recipes) (dr u recipes) w ok]
  unfold actual chosen commitments bl dr
  rfl

def commands := limit u.base.fuel (budget l) u.base.br u.base.ks u.base.rl u.base.rr

theorem bound (ok : FirstOnly l) (positive : 0 < u.base.fuel)
    (cover : Pool) (covered : ∀ r, pool (recipes r) ⊆ cover) :
    law {w | ¬ Complete u.base.d u.base.fuel (actual aux l u recipes fields b d w) w} ≤
      risk (commands l u) 1 cover.card + (commands l u : ENNReal) * loss u.base.fuel := by
  let prog := program aux l u recipes fields b d
  have h := selected_job aux l u recipes fields b d ok
  have eq : selected prog = actual aux l u recipes fields b d := funext fun w => (h w).1
  rw [← eq]
  apply WhirHonestJointHistory.bound u.base.d u.base.fuel prog (budget l) positive cover
  · exact fun w => (h w).2.le
  · intro w
    rw [eq]
    exact covered (digest aux l w (compiled u) u.aux 0 0)

end
end FormalProof4FHE.HasteBoots.WhirHonestFixedSampling
