module
public import FormalProof4FHE.HasteBoots.WhirHonestLocalReader
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryRun

@[expose] public section
/-! Reduce validity of the installed writer to the circuit, output
and four local reader comparisons. Source rows are checked on the seed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegistryWriter
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed assignment)
open WhirHonestPackageRun (InputPlan sample)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestEarlyRoots (Separate)
open WhirHonestRegistryPlacement (Within)
open WhirHonestRegistryReplay (key updated)
open WhirHonestCompiledWriter (commitments Valid)
open WhirHonestCompiledPackage (parent)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestStageRegistry (entry)
open WhirHonestMatchedSampling (Matched)
open WhirHonestProducerPair (output)
open WhirHonestGuardedProducer (recipe_run)
open WhirHonestCheckedRoutes (test routes)
open WhirHonestLoop (Run)
open WhirRootRegistration (packets)
open WhirHonestEncodedReader (Bank Uses)
open WhirHonestLocalReader (Pair linked)
open WhirHonestPackageSampler (left right)
noncomputable section

variable (u : Fixed) (x : InputPlan u)

def Sources :=
  ∃ (b : Bank u.base.rl) (d : Bank u.base.rr), Uses u.base.l b ∧ Uses u.base.z d ∧
    (b x.br.head).rows = x.br.src.v ∧ (d x.ks.head).rows = x.ks.src.v

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (w : World) (fields : Roots → Fields u.base.index u.base.k) (y : InputPlan u)

theorem valid_iff (sep : Separate l) (pos : 0 < u.base.attempts)
    (route : test u.base = true) (src : Sources u x)
    (ok : Matched aux l u x fields w y)
    (room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w y)) :
    let pkg := entry u.base.d u.base.fuel u.aux w y
    let f := updated aux l u w pkg room
    let h := fields (commitments u y w aux l)
    let p := parent f y w aux l h.header
    packets f.base.reg p = pkg →
    ((∃ r s, Valid f y w aux l h r s) ↔
      WhirHonestBaseCircuit.Template (assignment f) p ∧
      u.claim.output = WhirPbsRelation.result u.claim ∧ Pair u pkg) := by
  intro pkg f h p eq
  obtain ⟨log,sampled⟩ := ok.sampled
  have run : Run w (sample f y) (packets f.base.reg p) log := by
    rw [eq]
    exact sampled
  have link := linked w f y run
  rw [eq] at link
  constructor
  · rintro ⟨r,s,v⟩
    exact ⟨v.template,v.result,link.mp v.readers⟩
  rintro ⟨template,result,pair⟩
  obtain ⟨r,s,obs,prod⟩ := ok.produced
  let b := x.base.job.layout.plan.left
  let d := x.base.job.layout.plan.right
  have same := WhirHonestRegistryReplay.replay aux l u w pkg room y sep h b d
  have replay := (congrArg (fun prog => Run w prog (output y r s) obs) same).mpr
    (prod u.base.attempts pos)
  obtain ⟨raw,safe⟩ := (recipe_run _ _ _ _ _ _ _ b d).mp replay
  refine ⟨r,s,template,result,⟨b,d,obs,raw⟩,routes y route,⟨log,run⟩,link.mpr pair,?_⟩
  have sources : Sources u y := by
    obtain ⟨_,_,_,rfl⟩ := ok.refreshed
    exact src
  obtain ⟨bl,dr,lb,rd,bs,ds⟩ := sources
  obtain ⟨br,ks⟩ := WhirHonestEncodedPackage.compatible f.base.d f.base.fuel f.aux y
    bl dr lb rd bs ds run
  refine ⟨br,ks,?_,?_⟩
  · unfold WhirHonestPrelude.job
    rw [eq]
    exact safe.1
  · unfold WhirHonestPrelude.job
    rw [eq]
    exact safe.2

end
end FormalProof4FHE.HasteBoots.WhirHonestRegistryWriter
