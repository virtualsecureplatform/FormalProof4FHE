module
public import FormalProof4FHE.HasteBoots.WhirHonestRootFamily

@[expose] public section
/-! Compose the checked lookup prelude and arithmetic package generator.
On a registered result, the verifier reproduces the observation log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPackageRun
open InputIndexedOracle NativeTranscript
open WhirAuxFork (Parent)
open WhirMultiplicity (Body)
open WhirStageReader (Package)
open WhirRootRegistration (packets)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageSampler (Recipe generate left right)
open WhirHonestPackageFields (Readers Routes stages)
open WhirPreludeTrace (events)
open WhirGroundQueries (answer)
open WhirForkExecution (Check next)
open WhirHonestLoop (Run parts done pure_run)
noncomputable section

variable (u : Fixed)
abbrev InputPlan := Recipe u.base.l u.base.z u.base.br u.base.ks u.base.n u.base.m u.base.k
abbrev Output := Package u.base.l u.base.z u.base.br u.base.ks u.base.n u.base.m u.base.k

variable (x : InputPlan u)

def sample := generate u.base.d u.base.fuel u.aux x

def program : Check ((Parent × Body u.base.k) × Output u) :=
  next (WhirHonestPrelude.run u) fun head =>
  next (sample u x) fun pkg =>
  .pure (some (head,pkg))

variable {w : World} {obs : List Observation} {p : Parent} {body : Body u.base.k} {pkg : Output u}

theorem exact_run :
    Run w (program u x) ((p,body),pkg) obs ↔
      answer (WhirHonestPrelude.run u) w = some (p,body) ∧ answer (sample u x) w = some pkg ∧
        obs = events w (WhirHonestPrelude.run u) ++ events w (sample u x) := by
  unfold program
  constructor
  · intro h
    obtain ⟨head,first,rest,hf,h',rfl⟩ := parts h
    obtain ⟨out,last,_,hl,ret,rfl⟩ := parts h'
    obtain ⟨eq,rfl⟩ := done ret
    cases eq
    unfold answer events
    unfold Run at hf hl
    rw [hf,hl,List.append_nil]
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hf,hl,rfl⟩
    rw [← List.append_nil (events w (sample u x))]
    exact WhirHonestLoop.join (WhirHonestCombined.observed w hf)
      (WhirHonestLoop.join (WhirHonestCombined.observed w hl) (pure_run _ _))

def Linked (par : Parent) (world : World) :=
  Readers u.base.d u.base.fuel (packets u.base.reg par) (events world (sample u x))

theorem data (h : Run w (program u x) ((p,body),packets u.base.reg p) obs)
    (routes : Routes x) (linked : Linked u x p w) :
    WhirHonestCompiledFields.Data u (left x) (right x) p w := by
  obtain ⟨hit,out,_⟩ := (exact_run u x).mp h
  have run := WhirHonestCombined.observed w out
  obtain ⟨br,ks⟩ := stages u.base.d u.base.fuel u.aux x run routes linked
  exact ⟨⟨body,hit⟩,br,ks,⟨x.flags.claims,
    WhirHonestPackageSampler.claims u.base.d u.base.fuel u.aux x run⟩⟩

theorem history (h : Run w (program u x) ((p,body),packets u.base.reg p) obs) :
    obs = WhirHonestCombined.log w u p := by
  obtain ⟨_,out,eq⟩ := (exact_run u x).mp h
  have log := WhirHonestPackageFields.exact_log u.base.d u.base.fuel u.aux x
    (WhirHonestCombined.observed w out)
  exact eq.trans (congrArg (events w (WhirHonestPrelude.run u) ++ ·) log)

theorem payload_runs (run : Run w (sample u x) pkg obs) :
    let pr := u.base.d
    let fuel := u.base.fuel
    Run w (WhirHonestStageSampler.replay _ pr fuel pkg.left.payload) pkg.left.payload.out
      (WhirHonestLogs.history pr fuel pkg.left w) ∧
    Run w (WhirHonestStageSampler.replay _ pr fuel pkg.right.payload) pkg.right.payload.out
      (WhirHonestLogs.history pr fuel pkg.right w) := by
  obtain ⟨out,ok,rfl⟩ := (WhirHonestPackageSampler.exact_run _ _ _ x).mp run
  let b := WhirHonestPackageSampler.fill x out
  have eq := WhirHonestPackageWriter.payloads u.aux b (left x) (right x) x.flags
  obtain ⟨_,_,br,ks,_⟩ := (WhirHonestStagePair.split _ _ _ x.br x.ks
    (b := b.left.payload) (d := b.right.payload)).mp ok
  intro pr fuel
  unfold WhirHonestLogs.history WhirHonestPackageSampler.assemble
  rw [eq.1,eq.2]
  exact ⟨WhirHonestCombined.observed w (WhirHonestStageSampler.passed _ _ _ _ _ br).1,
    WhirHonestCombined.observed w (WhirHonestStageSampler.passed _ _ _ _ _ ks).1⟩

theorem replay (h : Run w (program u x) ((p,body),packets u.base.reg p) obs) :
    Run w (WhirHonestCombined.program u) (p,body) obs := by
  obtain ⟨hit,out,_⟩ := (exact_run u x).mp h
  obtain ⟨br,ks⟩ := payload_runs u x (WhirHonestCombined.observed w out)
  rw [history u x h]
  unfold WhirHonestCombined.program WhirHonestCombined.log
  refine WhirHonestLoop.join (WhirHonestCombined.observed w hit) (WhirHonestLoop.join br ?_)
  rw [← List.append_nil (WhirHonestLogs.history _ _ _ w)]
  exact WhirHonestLoop.join ks (pure_run _ _)

open WhirHonestRootFamily (Coherent produced register)

theorem registered (recipes : Parent → InputPlan u)
    (outputs : ∀ q, WhirHonestPackageSampler.Pair (recipes q))
    (ok : Coherent (produced u.aux recipes outputs))
    (reg : u.base.reg = register (produced u.aux recipes outputs))
    (hit : answer (WhirHonestPrelude.run u) w = some (p,body))
    (run : Run w (WhirHonestStagePair.both u.base.d u.base.fuel u.aux
      (recipes p).br (recipes p).ks) (outputs p) obs) :
    Run w (program u (recipes p)) ((p,body),packets u.base.reg p)
      (events w (WhirHonestPrelude.run u) ++ obs) := by
  have h := WhirHonestRootFamily.sampled u.aux recipes outputs ok p run
  rw [← reg] at h
  apply (exact_run u (recipes p)).mpr
  exact ⟨hit,congrArg Prod.fst h,congrArg (events w (WhirHonestPrelude.run u) ++ ·)
    (congrArg Prod.snd h).symm⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPackageRun
