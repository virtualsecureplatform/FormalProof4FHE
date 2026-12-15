module
public import FormalProof4FHE.HasteBoots.WhirHonestStageRun

@[expose] public section
/-! Derive both stage audits and compiled completeness from sampled messages. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGenerated
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup Draws)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch)
open WhirHonestStageInputs (Prover)
open WhirHonestStageRun (Written)
open WhirHonestRetryProver (Safe)
open WhirHonestRetries (Accepted ValidPadding)
open WhirHonestPadding (Avoids)
open WhirHonestArithmetic (Messages words)
open WhirRootRegistration (packets)
open WhirFixedAssignment (Fixed compiled assignment)
open WhirAuxFork (Parent)
open WhirHonestBranches (parent br ks)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (Header complete draws)
open WhirHonestChain (Nonces)
open WhirHonestLayout (Layout standalone)
open WhirHonestParent (Clean Early)
noncomputable section

variable {s : Setup} {n m r : ℕ}


structure Retry (x : Prover s r) (ds : Draws s) (pr : Digest) (fuel attempts : ℕ)
    (world : World) (obs : List Observation) : Prop where
  passed : ∃ pre post, WhirForkExecution.Passed world obs
    (WhirLookupRetry.challenges pr fuel attempts _ (WhirLookupLayout.rows s.keys) pre) (post,ds)
  padding : Avoids x.plan ds

theorem safe {x : Prover s r} {ds : Draws s} {pr : Digest} {fuel attempts : ℕ}
    {world : World} {obs : List Observation}
    (h : Retry x ds pr fuel attempts world obs) : Safe x ds := by
  obtain ⟨_,_,ok⟩ := h.passed
  exact ⟨WhirHonestRetries.accepted ds pr fuel attempts ok,h.padding⟩

variable (u : Fixed) (b : Prover (compiled u).br (compiled u).rl)
    (d : Prover (compiled u).ks (compiled u).rr) (p : Parent)

structure Transcript (world : World) (obs : List Observation) : Prop where
  agree : ObservationReplay.Agrees (WhirSharedMachine.shared world) obs
  left : Written u.base.d u.base.fuel u.aux (packets u.base.reg p).left b world obs
  right : Written u.base.d u.base.fuel u.aux (packets u.base.reg p).right d world obs
  brRetry : Retry b (packets u.base.reg p).job.layout.plan.left.stage.draws
    u.base.d u.base.fuel u.base.attempts world obs
  ksRetry : Retry d (packets u.base.reg p).job.layout.plan.right.stage.draws
    u.base.d u.base.fuel u.base.attempts world obs
  claims : let plan := (packets u.base.reg p).job.layout.plan
           ∃ flags, plan.claims = words u.aux plan flags


theorem pair {world : World} {obs : List Observation} (h : Transcript u b d p world obs) :
    WhirStageAudit.Pair u.base.l u.base.z u.base.d u.base.fuel (packets u.base.reg) p world obs :=
  ⟨WhirHonestStageRun.draws _ _ _ _ _ h.left.emitted h.agree,
    WhirHonestStageRun.draws _ _ _ _ _ h.right.emitted h.agree⟩

theorem messages {world : World} {obs : List Observation} (h : Transcript u b d p world obs) :
    WhirHonestRetryProver.Transcript u b d p :=
  ⟨WhirHonestStageRun.written _ _ _ _ _ h.left h.agree,
    WhirHonestStageRun.written _ _ _ _ _ h.right h.agree,safe h.brRetry,safe h.ksRetry,h.claims⟩

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)
    (h : Header) (v : ℕ → K) (ns : Nonces)

structure Valid : Prop where
  template : WhirHonestBaseCircuit.Template (assignment u) (parent aux l w h u b d)
  result : u.claim.output = WhirPbsRelation.result u.claim
  transcript : ∃ obs, Transcript u b d (parent aux l w h u b d) w obs

theorem verified (ok : Valid u b d aux l w h) :
    WhirHonestRetryProver.Valid u b d aux l w h :=
  ⟨ok.template,ok.result,messages u b d _ ok.transcript.choose_spec⟩

theorem grouped (early : Early l) (ok : Valid u b d aux l w h) :
    complete aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ∧
      Clean aux l w (compiled u) u.aux (br u b) (ks u d) :=
  WhirHonestRetryProver.grouped u b d aux l w h v ns early (verified u b d aux l w h ok)

theorem single (ok : Valid u b d aux standalone w h) :
    complete aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns :=
  WhirHonestRetryProver.single u b d aux w h v ns (verified u b d aux standalone w h ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestGenerated
