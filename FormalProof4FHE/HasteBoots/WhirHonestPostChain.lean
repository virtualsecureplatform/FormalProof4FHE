module
public import FormalProof4FHE.HasteBoots.WhirHonestPostStage

@[expose] public section
/-! Schedule the three table commitments and four nonce searches.
The next state reads the opened rows, so authentication paths need
not be computed to obtain the scalar inputs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPostChain
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOodBinding (Edge Auxiliary put)
open WhirHonestChain (Setup Nonces state0 state1 state2 state3 row0 row1 row2 row3)
open WhirHonestStage (Result)
open WhirHonestRootProgram (computed)
open WhirHonestShift (table)
open WhirMultiProof (ext)
open WhirProofLoop (challenges)
open WhirContinuation (endInput)
open WhirForkExecution (Check next)
open WhirHonestMining (win winner cap)
open WhirProofRounds (commit request)
open WhirSharedMachine (shared)
open OracleProgram (Program)
open NativeBabyBearLookupLogBudget (Entries)
open WhirHonestStageRisk (seqCost)
open WhirHonestCovered (requestCost)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (c : Setup) (batches : ℕ)

def root {b k d t : ℕ} (edge : Edge S R q b k d t g) (round : ℕ) (a : ℕ → K) :=
  WhirHonestRootProgram.program (fun i => ext c.inst.commitments.ctx round i) (table edge a) b

def finalRoot (a : ℕ → K) :=
  WhirHonestRootProgram.program (fun i => ext c.inst.commitments.ctx 3 i)
    (WhirFinalCode.table aux.last.w a) 13

def one := WhirHonestPostStage.program aux.first 0 c.fuel batches (state0 c)
  (row0 c) c.pre (root c aux.second 1)

def two (x : Result 2) := WhirHonestPostStage.program aux.second 1 c.fuel batches
  (state1 aux 0 c x) (row1 c x) x.out.reply.post (root c aux.third 2)

def three (x : Result 2) (y : Result 3) := WhirHonestPostStage.program aux.third 2 c.fuel batches
  (state2 aux 0 c x y) (row2 c x y) y.out.reply.post (finalRoot aux c)

def last (x : Result 2) (y z : Result 3) := WhirHonestQuadratic.program aux.last.profile 3 c.fuel 1
  (put (state3 aux 0 c x y z) (row3 c x y z)) 0 z.out.reply.post

def transcript (x : Result 2) (y z : Result 3) (r : WhirHonestExecute.Result 1) :=
  commit (WhirFinalCode.message (row3 c x y z) (challenges r.2) 0)
    (endInput aux.last.profile z.out r.2)

def program : Check Nonces :=
  next (one aux c batches) fun x =>
  next (two aux c batches x) fun y =>
  next (three aux c batches x y) fun z =>
  next (last aux c x y z) fun r =>
  next (request (win g batches (transcript aux c x y z r))) fun found =>
    .pure (some ⟨x.stage.msg.nonce,y.stage.msg.nonce,z.stage.msg.nonce,winner found⟩)

def budget (fuel batches g : ℕ) :=
  WhirHonestPostStage.cost fuel batches g 2 (2^14-1) +
  (WhirHonestPostStage.cost fuel batches g 3 (2^13-1) +
  (WhirHonestPostStage.cost fuel batches g 3 (2^14-1) +
  (1*(fuel+3) + ((2 + cap g batches) + 0))))

variable (w : World)

theorem computedRoot {b k d t : ℕ} (edge : Edge S R q b k d t g) (round : ℕ) (a : ℕ → K) :
    WhirHonestRootProgram.Computes w (root c edge round a)
      (WhirHonestChain.tree w c edge round a) (2^(b+1)-1) :=
  computed w (fun i => ext c.inst.commitments.ctx round i) (table edge a) b

theorem computedFinal (a : ℕ → K) :
    WhirHonestRootProgram.Computes w (finalRoot aux c a)
      (WhirHonestChain.root3 aux w c a) (2^14-1) :=
  computed w (fun i => ext c.inst.commitments.ctx 3 i) (WhirFinalCode.table aux.last.w a) 13

theorem bounded :
    Entries (program aux c batches) (shared w) (budget c.fuel batches g) := by
  unfold program budget one two three last
  apply seqCost _ (WhirHonestPostStage.budget _ _ _ _ _ _ _ _ _ _
    (fun a => (computedRoot c w aux.second 1 a).2.le))
  intro x
  apply seqCost _ (WhirHonestPostStage.budget _ _ _ _ _ _ _ _ _ _
    (fun a => (computedRoot c w aux.third 2 a).2.le))
  intro y
  apply seqCost _ (WhirHonestPostStage.budget _ _ _ _ _ _ _ _ _ _
    (fun a => (computedFinal aux c w a).2.le))
  intro z
  apply seqCost _ (WhirHonestQuadratic.budget _ _ _ _ _ _ _ _)
  intro r
  exact seqCost _ (requestCost _ (WhirHonestMining.cost _ _ _ _)) fun _ => Entries.pure _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestPostChain
