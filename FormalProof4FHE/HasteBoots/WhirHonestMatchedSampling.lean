module
public import FormalProof4FHE.HasteBoots.WhirHonestMatch
public import FormalProof4FHE.HasteBoots.WhirHonestFixedSampling

@[expose] public section
/-! The seed recipe fixes the input plans and positions. Populate its
challenge fields from the first successful producer, preserving the
compiled commitment vector and all subsequent retry replays. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMatchedSampling
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan sample)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestFourRoots (Roots)
open WhirHonestCompiledWriter (commitments)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (left right)
open WhirHonestStageRegistry (entry Ready exact_entry)
open WhirHonestProducerPair (output)
open WhirHonestGuardedProducer (checked)
open WhirHonestLoop (Run)
open WhirHonestRefresh (Fits recipe plans)
open WhirHonestMatch (Flat fits ready replay)
open WhirHonestRechain (Prefix)
open WhirHonestDenominatorPair (Pair)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (x : InputPlan u) (fields : Roots → Fields u.base.index u.base.k)
    (w : World)

def produce (attempts : ℕ) :=
  let v := commitments u x w aux l
  checked u.base.d u.base.fuel attempts u.aux x (fields v) v
    x.base.job.layout.plan.left x.base.job.layout.plan.right

def Compatible :=
  ∀ out obs, Run w (produce aux l u x fields w 1) out obs →
    Prefix x.base.left out.1.1 ∧ Prefix x.base.right out.2.1

theorem automatic (flat : Flat x) : Compatible aux l u x fields w :=
  fun _ _ _ => ⟨WhirHonestRechain.empty _ _ flat.1,WhirHonestRechain.empty _ _ flat.2⟩

structure Matched (y : InputPlan u) : Prop where
  refreshed : ∃ b d, ∃ ok : Fits x b d, y = recipe x b d ok
  leftPlan : left y = left x
  rightPlan : right y = right x
  roots : ∀ world, commitments u y world aux l = commitments u x world aux l
  sampled : ∃ log, Run w (sample u y) (entry u.base.d u.base.fuel u.aux w y) log
  produced : ∃ r s obs, ∀ attempts : ℕ, 0 < attempts →
    let v := commitments u y w aux l
    Run w (checked u.base.d u.base.fuel attempts u.aux y (fields v) v
      x.base.job.layout.plan.left x.base.job.layout.plan.right) (output y r s) obs

theorem filled (stage : Ready u.base.d u.base.fuel u.aux w x)
    (out : Pair u.base.br u.base.ks u.base.n u.base.m) (obs : List Observation)
    (run : ∀ attempts : ℕ, 0 < attempts → Run w (produce aux l u x fields w attempts) out obs)
    (ok : Compatible aux l u x fields w) :
    ∃ y, Matched aux l u x fields w y := by
  have first := run 1 (by decide)
  obtain ⟨bl,dr⟩ := WhirHonestChainPosition.pair u.base.d u.base.fuel 1 u.aux x _ _ _ _ first
  obtain ⟨bp,dp⟩ := ok out obs first
  have fit : Fits x out.1.1 out.2.1 := ⟨bl,dr,bp,dp⟩
  let y := recipe x out.1.1 out.2.1 fit
  obtain ⟨pl,pr⟩ := plans x out.1.1 out.2.1 fit
  have eq (world) : commitments u y world aux l = commitments u x world aux l := by
    exact congrArg₂ (fun p q => WhirHonestPathHeader.roots aux l world
      (WhirFixedAssignment.compiled u) u.aux (WhirHonestCompiledFields.br u p)
      (WhirHonestCompiledFields.ks u q)) pl pr
  refine ⟨y,⟨_,_,fit,rfl⟩,pl,pr,eq,(exact_entry u.base.d u.base.fuel u.aux w y).mpr ?_,
    out.1.2,out.2.2,obs,?_⟩
  · exact (ready u.base.d u.base.fuel u.aux x _ _ fit w).mpr stage
  · intro attempts pos v
    unfold v
    rw [eq]
    exact replay u.base.d u.base.fuel attempts u.aux x _ _ _ _ (run attempts pos) fit

end
end FormalProof4FHE.HasteBoots.WhirHonestMatchedSampling
