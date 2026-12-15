module
public import FormalProof4FHE.HasteBoots.WhirHonestPadding

@[expose] public section
/-! Use the retry result at both branches of the compiled prover. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRetryProver
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirLookupRegistration (Setup Draws)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch)
open WhirHonestStageInputs (Prover)
open WhirHonestStageArithmetic (Written leaves)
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

def Safe (x : Prover s r) (ds : Draws s) := Accepted ds ∧ Avoids x.plan ds

theorem sampled (x : Prover s r) (ds : Draws s) (pr : Digest) (fuel attempts : ℕ)
    {w : World} {log : List Observation} {pre post : Input}
    (run : WhirForkExecution.Passed w log (WhirLookupRetry.challenges pr fuel attempts _
      (WhirLookupLayout.rows s.keys) pre) (post,ds))
    (pad : ValidPadding x.plan) : Safe x ds :=
  ⟨WhirHonestRetries.accepted ds pr fuel attempts run,WhirHonestPadding.automatic x.plan ds pad⟩

theorem nonzero {c : Chain s n m} {d : Data s} {cfg : Spec d.shape.extra r}
    {a : WhirOtp.Memory} {pr : Digest} {b : Branch c d cfg} {x : Prover s r}
    (h : Written a b pr x) (ok : Safe x c.stage.draws) :
    ∀ i, WhirGkrTree.Nonzero (leaves b x) i := by
  have nz := (WhirHonestPadding.criterion x.plan c.stage.draws ok.1).mpr ok.2
  rw [h.desc,WhirGkrBooks.evaluated c d _ _ (WhirHonestPointers.agrees x.plan b h.layout)] at nz
  exact nz

variable (u : Fixed) (b : Prover (compiled u).br (compiled u).rl)
    (d : Prover (compiled u).ks (compiled u).rr) (p : Parent)

structure Transcript : Prop where
  left : Written u.aux (packets u.base.reg p).left u.base.d b
  right : Written u.aux (packets u.base.reg p).right u.base.d d
  brRetry : Safe b (packets u.base.reg p).job.layout.plan.left.stage.draws
  ksRetry : Safe d (packets u.base.reg p).job.layout.plan.right.stage.draws
  claims : let plan := (packets u.base.reg p).job.layout.plan
           ∃ flags, plan.claims = words u.aux plan flags

theorem messages (h : Transcript u b d p) : Messages u b d p :=
  ⟨h.left,h.right,nonzero h.left h.brRetry,nonzero h.right h.ksRetry,h.claims⟩

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout) (w : World)
    (h : Header) (v : ℕ → K) (ns : Nonces)

structure Valid : Prop where
  template : WhirHonestBaseCircuit.Template (assignment u) (parent aux l w h u b d)
  result : u.claim.output = WhirPbsRelation.result u.claim
  transcript : Transcript u b d (parent aux l w h u b d)

theorem verified (ok : Valid u b d aux l w h) :
    WhirHonestArithmetic.Valid u b d aux l w h :=
  ⟨ok.template,ok.result,messages u b d _ ok.transcript⟩

theorem grouped (early : Early l) (ok : Valid u b d aux l w h) :
    complete aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux l w (compiled u) h u.aux (br u b) (ks u d) v ns ∧
      Clean aux l w (compiled u) u.aux (br u b) (ks u d) :=
  WhirHonestArithmetic.grouped u b d aux l w h v ns early (verified u b d aux l w h ok)

theorem single (ok : Valid u b d aux standalone w h) :
    complete aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns ↔
      draws aux standalone w (compiled u) h u.aux (br u b) (ks u d) v ns :=
  WhirHonestArithmetic.single u b d aux w h v ns (verified u b d aux standalone w h ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestRetryProver
