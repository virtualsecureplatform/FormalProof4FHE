module
public import FormalProof4FHE.HasteBoots.WhirHonestReachedMining
public import FormalProof4FHE.HasteBoots.WhirHonestPostReplay

@[expose] public section
/-! Apply the log-local mining guarantee to all four stages. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReachedReplay
open WhirHonestReachedMining (Ready)
noncomputable section

section
open WhirHonestPostStage (program)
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
open WhirHonestMining (cap)
open WhirHonestStageRisk (seqCost scalarCost)
open NativeBabyBearLookupLogBudget (Entries)
open OracleProgram (Program)


variable {S R : Type} {q b k d t g : ℕ} (edge : Edge S R q b k d t g)
    (round fuel batches : ℕ) (s : State K) (a : ℕ → K) (pre : Input)
    (root : (ℕ → K) → Program Digest)

variable (w : World)

private theorem stage (log : List Observation) (pos : 0 < fuel)
    (ok : Enough w log edge.profile fuel) (mine : Ready g batches w log)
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
  apply WhirHonestCovered.seq w log (WhirHonestReachedMining.generated _ _ _ _ _ _ _ mine)
  intro pair hp
  apply WhirHonestCovered.seq w log (draw _ _ _ _ pos ok _ _)
  intro x hx
  apply done
  refine ⟨hp.1,?_⟩
  simp only [generate,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨checks,hc,z,hz,pair.2,hp.2,x,hx,rfl⟩

end

open WhirHonestPostReplay (Small Clear passes first_state second_state third_state)
open WhirHonestChain (state1 state2 state3)
open InputIndexedOracle NativeTranscript
open WhirOodBinding (Auxiliary put Edge)
open WhirHonestChain (Setup Nonces first second third last Valid build)
open WhirHonestPostChain (program one two three computedRoot computedFinal transcript)
open WhirHonestMining (cap)
open WhirHonestCovered (Returns Enough read done)
open WhirHonestStage (Result)
open WhirHonestFailure (Rejected rejected)
open WhirJointQueries (Nonce)


section
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State)
open WhirHonestStage (generate)
open OracleProgram (Program)
variable {S R : Type} {q b k d t g : ℕ} (edge : Edge S R q b k d t g)
    (round fuel batches : ℕ) (s : State K) (a : ℕ → K) (pre : Input)
    (root : (ℕ → K) → Program Digest)

variable (w : World)
private theorem checked (log : List Observation) (pos : 0 < fuel)
    (ok : Enough w log edge.profile fuel) (mine : Ready g batches w log)
    (digest : (ℕ → K) → Digest) {cost : ℕ} (eq : ∀ src, WhirHonestRootProgram.Computes w (root src) (digest src) cost) :
    Returns w log (WhirHonestPostStage.program edge round fuel batches s a pre root) (fun r =>
      r.stage.msg.nonce.val < cap g batches ∧
      generate edge w round fuel s a pre digest r.stage.msg.nonce = some r) :=
  stage edge round fuel batches s a pre root w log pos ok mine digest
    (fun src => (eq src).1)
end

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (c : Setup) (batches : ℕ)
    (w : World)

variable (log : List Observation) (pos : 0 < c.fuel) (ok : Clear aux c w log)
    (mine : Ready g batches w log)
include pos ok mine

private theorem step1 : Returns w log (one aux c batches) (fun x =>
    x.stage.msg.nonce.val < cap g batches ∧ first aux w c x.stage.msg.nonce = some x) :=
  checked _ _ _ _ _ _ _ _ _ _ pos ok.first mine _
    (fun a => (computedRoot c w aux.second 1 a))

private theorem step2 (x : Result 2) : Returns w log (two aux c batches x) (fun y =>
    y.stage.msg.nonce.val < cap g batches ∧ second aux w c x y.stage.msg.nonce = some y) := by
  unfold two
  rw [first_state aux c w x]
  exact checked _ _ _ _ _ _ _ _ _ _ pos ok.second mine _
    (fun a => (computedRoot c w aux.third 2 a))

private theorem step3 (x : Result 2) (y : Result 3) : Returns w log (three aux c batches x y)
    (fun z => z.stage.msg.nonce.val < cap g batches ∧ third aux w c x y z.stage.msg.nonce = some z) := by
  unfold three
  rw [second_state aux c w x y]
  exact checked _ _ _ _ _ _ _ _ _ _ pos ok.third mine _
    (fun a => (computedFinal aux c w a))

omit mine in
private theorem step4 (x : Result 2) (y z : Result 3) :
    Returns w log (WhirHonestPostChain.last aux c x y z)
      (fun r => last aux w c x y z = some r) := by
  unfold WhirHonestPostChain.last
  rw [third_state aux c w x y z]
  exact WhirHonestQuadratic.generated _ _ _ _ _ _ _ _ _ pos ok.last

omit pos ok in
private theorem mined (x : Result 2) (y z : Result 3) (r : WhirHonestExecute.Result 1) :
    Returns w log (WhirProofRounds.request
      (WhirHonestMining.win g batches (transcript aux c x y z r)))
      (fun found => let n := WhirHonestMining.winner found
                    n.val < cap g batches ∧ Valid aux w c x y z r n) := by
  intro sub
  obtain ⟨found,hit,eq⟩ := read w log _ sub
  refine ⟨found,hit,?_⟩
  rw [← eq]
  exact WhirHonestReachedMining.valid g batches (transcript aux c x y z r) w log mine sub

theorem generated :
    Returns w log (program aux c batches) (fun ns => Small g batches ns ∧ ¬ Rejected aux w c ns) := by
  unfold program
  apply WhirHonestCovered.seq w log (step1 aux c batches w log pos ok mine)
  intro x hx
  apply WhirHonestCovered.seq w log (step2 aux c batches w log pos ok mine x)
  intro y hy
  apply WhirHonestCovered.seq w log (step3 aux c batches w log pos ok mine x y)
  intro z hz
  apply WhirHonestCovered.seq w log (step4 aux c w log pos ok x y z)
  intro r hr
  apply WhirHonestCovered.seq w log (mined aux c batches w log mine x y z r)
  intro found valid
  apply done
  exact ⟨⟨hx.1,hy.1,hz.1,valid.1⟩,passes aux c w x y z r _ hx.2 hy.2 hz.2 hr valid.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestReachedReplay
