module
public import FormalProof4FHE.HasteBoots.WhirHonestStagePair
public import FormalProof4FHE.HasteBoots.WhirPreludeObserved

@[expose] public section
/-! Recover the lookup draws from the actual child prefixes in the prelude. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPrelude
open InputIndexedOracle NativeTranscript
open WhirHonestGenerated (Retry Transcript)
open WhirLookupRegistration (before released rawBefore)
open WhirForkExecution (Passed split returned)
open WhirFixedAssignment (Fixed compiled)
open WhirRootRegistration (packets)
open WhirAuxFork (Parent)
open WhirHonestStageInputs (Prover)
open WhirHonestPadding (Avoids)
open WhirHonestStageRun (Written)
open WhirHonestArithmetic (words)
noncomputable section

variable (u : Fixed) (b : Prover (compiled u).br (compiled u).rl)
    (d : Prover (compiled u).ks (compiled u).rr) (p : Parent)
    {w : World} {obs : List Observation} {body : WhirMultiplicity.Body u.base.k}

def job (par : Parent) := (packets u.base.reg par).job

def checked := WhirPreludeObserved.guardMode u.base.d u.base.fuel u.base.attempts
  u.base.mode (job u)

def run := before u.base.d u.base.fuel u.base.attempts u.base.br u.base.ks (checked u)

theorem retries (hit : Passed w obs (run u) (p,body))
    (bl : Avoids b.plan (job u p).layout.plan.left.stage.draws)
    (dr : Avoids d.plan (job u p).layout.plan.right.stage.draws) :
    Retry b (job u p).layout.plan.left.stage.draws u.base.d u.base.fuel u.base.attempts w obs ∧
    Retry d (job u p).layout.plan.right.stage.draws u.base.d u.base.fuel u.base.attempts w obs := by
  obtain ⟨allow,raw⟩ := released _ _ _ _ _ _ hit
  unfold rawBefore at raw
  obtain ⟨⟨st,l⟩,hi,rest⟩ := split raw
  obtain ⟨x,hx,rest⟩ := split rest
  obtain ⟨r,hr,rest⟩ := split rest
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨o,ho,ret⟩ := split rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (returned ret)
  obtain ⟨left,right⟩ := WhirPreludeObserved.logged u.base.d u.base.fuel u.base.attempts
    u.base.mode (job u) w allow obs st l x r y o hi hx hr hy ho
  obtain ⟨first,_,_,_,hl,_⟩ := left.2.2
  obtain ⟨second,_,_,_,hr',_⟩ := right.2.2
  exact ⟨⟨⟨_,first,hl⟩,bl⟩,⟨⟨_,second,hr'⟩,dr⟩⟩

theorem transcript (hit : Passed w obs (run u) (p,body))
    (agree : ObservationReplay.Agrees (WhirSharedMachine.shared w) obs)
    (left : Written u.base.d u.base.fuel u.aux (packets u.base.reg p).left b w obs)
    (right : Written u.base.d u.base.fuel u.aux (packets u.base.reg p).right d w obs)
    (bl : Avoids b.plan (job u p).layout.plan.left.stage.draws)
    (dr : Avoids d.plan (job u p).layout.plan.right.stage.draws)
    (claims : let plan := (job u p).layout.plan
              ∃ flags, plan.claims = words u.aux plan flags) :
    Transcript u b d p w obs := by
  obtain ⟨br,ks⟩ := retries u b d p hit bl dr
  exact ⟨agree,left,right,br,ks,claims⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPrelude
