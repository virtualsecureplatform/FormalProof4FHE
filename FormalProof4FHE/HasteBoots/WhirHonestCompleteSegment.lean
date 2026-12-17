module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteLogs

@[expose] public section
/-! Construct the main sumcheck and exchange on the wider main domains. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteSegment
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOodBinding (put pointTag)
open WhirMainFold (Edge)
open WhirHonestStage (Result)
open WhirProofLoop (Output Stage post after challenges)
open WhirProofRounds (Message exchange draw key afterPoint)
open WhirJointQueries (Nonce)
open WhirGroundQueries (answer)
open WhirForkExecution (scalar)
open WhirSharedSumcheck (State gammaTag folds)
open WhirClaimWords (encode decoded)
open WhirHonestShift (claimed)
open WhirCosetEvaluation (value)
open WhirHonestPrepare (success)
noncomputable section

variable {S R : Type} {q b k d t g : ℕ} (edge : Edge S R q b k d t g)
    (w : World) (round fuel : ℕ) (s : State K) (a : ℕ → K) (pre : Input)
    (root : (ℕ → K) → Digest) (nonce : Nonce)

def generate : Option (Result k) :=
  (WhirHonestExecute.generate w edge.profile round fuel k (put s a) 0 pre).bind fun checks =>
  let src := folds (List.ofFn (challenges checks.2)) a
  let digest := root src
  let start := post k checks.2 pre
  (answer (scalar edge.profile fuel pointTag (key round ⟨digest,0,nonce⟩ start)) w).bind fun z =>
  let msg : Message := ⟨digest,encode (value d src z.2) (fun _ => false),nonce⟩
  (answer (draw (afterPoint edge.profile round msg z.1) nonce g b t) w).bind fun qs =>
  (answer (scalar edge.profile fuel gammaTag qs.post.input) w).bind fun x =>
    some ⟨⟨checks.1,msg⟩,⟨checks.2,z.2,qs,x.2,x.1⟩⟩

structure Ready (r : Result k) : Prop where
  checks : WhirHonestExecute.generate w edge.profile round fuel k (put s a) 0 pre =
    some (r.stage.checks,r.out.trace)
  reply : answer (exchange edge.profile round fuel b t g r.stage.msg (after pre r.out)) w =
    some r.out.reply
  next : r.stage.msg.nextRoot = root (claimed a r.out)
  ood : WhirMultiProof.extValue r.stage.msg.ood = value d (claimed a r.out) r.out.reply.z

theorem ready (r : Result k) (h : generate edge w round fuel s a pre root nonce = some r) :
    Ready edge w round fuel s a pre root r := by
  simp only [generate,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨checks,gen,z,hz,qs,hq,x,hx,rfl⟩ := h
  refine ⟨gen,?_,rfl,decoded _ _⟩
  rw [exchange,success]
  refine ⟨z,hz,?_⟩
  rw [success]
  refine ⟨qs,hq,?_⟩
  rw [success]
  exact ⟨x,hx,rfl⟩

theorem segment (r : Result k) (ok : (put s a).Correct) (sz : s.size = 2^k * 2^d)
    (h : Ready edge w round fuel s a pre root r) :
    answer (WhirMainSegment.program edge round fuel s pre r.stage) w = some r.out ∧
    (WhirProofLoop.advance k r.stage.checks r.out.trace (put s a)).Correct := by
  have replay := WhirHonestExecute.replay w edge.profile round fuel k (put s a) 0 pre
    (r.stage.checks,r.out.trace) ok (2^d) sz h.checks
  refine ⟨?_,replay.2.1⟩
  rw [WhirMainSegment.program,success]
  refine ⟨r.out.trace,replay.1,?_⟩
  rw [success]
  exact ⟨r.out.reply,h.reply,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteSegment
