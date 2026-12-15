module
public import FormalProof4FHE.HasteBoots.WhirHonestMining
public import FormalProof4FHE.HasteBoots.WhirHonestQuadratic

@[expose] public section
/-! Mine after the evaluation is fixed, then draw gamma using the
selected query transcript. Replay uses the original stage generator. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPostStage
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOodBinding (Edge put pointTag)
open WhirProofLoop (post challenges)
open WhirProofRounds (Message request key afterPoint)
open WhirGroundQueries (answer)
open WhirForkExecution (Check next scalar)
open WhirSharedSumcheck (State gammaTag folds)
open WhirClaimWords (encode)
open WhirCosetEvaluation (value)
open WhirHonestStage (Result generate)
open WhirHonestCovered (Returns Enough draw read done requestCost)
open WhirHonestMining (cap Good)
open WhirHonestStageRisk (seqCost scalarCost)
open NativeBabyBearLookupLogBudget (Entries)
open OracleProgram (Program)
noncomputable section

variable {S R : Type} {q b k d t g : ℕ} (edge : Edge S R q b k d t g)
    (round fuel batches : ℕ) (s : State K) (a : ℕ → K) (pre : Input)
    (root : (ℕ → K) → Program Digest)

def program : Check (Result k) :=
  next (WhirHonestQuadratic.program edge.profile round fuel k (put s a) 0 pre) fun checks =>
  let src := folds (List.ofFn (challenges checks.2)) a
  next (request (root src)) fun digest =>
  let start := post k checks.2 pre
  next (scalar edge.profile fuel pointTag (key round ⟨digest,0,0⟩ start)) fun z =>
  let eval := encode (value d src z.2) (fun _ => false)
  let tr := afterPoint edge.profile round ⟨digest,eval,0⟩ z.1
  next (WhirHonestMining.program g batches tr b t) fun pair =>
  next (scalar edge.profile fuel gammaTag pair.2.post.input) fun x =>
    .pure (some ⟨⟨checks.1,⟨digest,eval,pair.1⟩⟩,⟨checks.2,z.2,pair.2,x.2,x.1⟩⟩)

variable (w : World)

theorem generated (log : List Observation) (pos : 0 < fuel)
    (ok : Enough w log edge.profile fuel) (mine : Good g batches w)
    (digest : (ℕ → K) → Digest) (eq : ∀ src, answer (root src) w = digest src) :
    Returns w log (program edge round fuel batches s a pre root) (fun r =>
      r.stage.msg.nonce.val < cap g batches ∧
      generate edge w round fuel s a pre digest r.stage.msg.nonce = some r) := by
  unfold program
  apply WhirHonestCovered.seq w log (WhirHonestQuadratic.generated _ _ _ _ _ _ _ _ _ pos ok)
  intro checks hc
  apply WhirHonestCovered.seq w log (read _ _ _)
  intro tree ht
  rw [eq] at ht
  subst tree
  apply WhirHonestCovered.seq w log (draw _ _ _ _ pos ok _ _)
  intro z hz
  apply WhirHonestCovered.seq w log (WhirHonestMining.generated _ _ _ _ _ _ _ mine)
  intro pair hp
  apply WhirHonestCovered.seq w log (draw _ _ _ _ pos ok _ _)
  intro x hx
  apply done
  refine ⟨hp.1,?_⟩
  simp only [generate,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨checks,hc,z,hz,pair.2,hp.2,x,hx,rfl⟩

def cost (fuel batches g k hashes : ℕ) :=
  k*(fuel+3) + (hashes + ((fuel+3) + ((2 + cap g batches + (2 + 0)) + ((fuel+3) + 0))))

theorem budget (hashes : ℕ) (le : ∀ src, Entries (root src) w hashes) :
    Entries (program edge round fuel batches s a pre root) w (cost fuel batches g k hashes) := by
  unfold program cost
  apply seqCost w (WhirHonestQuadratic.budget _ _ _ _ _ _ _ _)
  intro
  apply seqCost w (requestCost w (le _))
  intro
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  apply seqCost w (WhirHonestMining.budget _ _ _ _ _ _)
  intro
  exact seqCost w (scalarCost _ _ _ _ _) fun _ => Entries.pure _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestPostStage
