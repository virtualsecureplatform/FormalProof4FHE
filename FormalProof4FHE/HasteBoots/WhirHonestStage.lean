module
public import FormalProof4FHE.HasteBoots.WhirHonestFirst

@[expose] public section
/-! Compute a round in transcript order. Only the next root enters
the point challenge. Encode the value after seeing that point. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStage
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOodBinding (Edge put pointTag)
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

structure Result (k : ℕ) where
  stage : Stage k
  out : Output k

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

def Failure :=
  WhirHonestExecute.Stalled w edge.profile round fuel k (put s a) 0 pre ∨
  ∃ checks, WhirHonestExecute.generate w edge.profile round fuel k (put s a) 0 pre = some checks ∧
    let src := folds (List.ofFn (challenges checks.2)) a
    let digest := root src
    let input := key round ⟨digest,0,nonce⟩ (post k checks.2 pre)
    (WhirGateFailure.Exhausted edge.profile fuel w pointTag input ∨
    ∃ z, answer (scalar edge.profile fuel pointTag input) w = some z ∧
      let msg : Message := ⟨digest,encode (value d src z.2) (fun _ => false),nonce⟩
      let tr := afterPoint edge.profile round msg z.1
      (¬ WhirHonestDraw.Valid w tr nonce g ∨
        WhirGateFailure.Exhausted edge.profile fuel w gammaTag
          (WhirHonestDraw.queries w tr nonce b t).post.input))

theorem failed :
    generate edge w round fuel s a pre root nonce = none ↔
      Failure edge w round fuel s a pre root nonce := by
  have bind {A B : Type} (x : Option A) (f : A → Option B) :
      x.bind f = none ↔ x = none ∨ ∃ y, x = some y ∧ f y = none := by
    cases x <;> simp
  rw [generate,Failure,bind,WhirHonestExecute.failure]
  apply or_congr Iff.rfl
  apply exists_congr
  intro checks
  apply and_congr Iff.rfl
  rw [bind,WhirGateFailure.exhausted]
  apply or_congr Iff.rfl
  apply exists_congr
  intro z
  apply and_congr Iff.rfl
  simp only [WhirHonestDraw.evaluate]
  split
  next good =>
    rw [Option.bind_some,bind,WhirGateFailure.exhausted]
    simp [good]
  next bad => simp [bad]

end
end FormalProof4FHE.HasteBoots.WhirHonestStage
