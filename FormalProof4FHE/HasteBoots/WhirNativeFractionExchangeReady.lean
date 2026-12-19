module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExchange

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExchangeReady
open InputIndexedOracle (World Input Byte bytes sha512)
open NativeTranscript (Transcript Observation utf8 absorb requestInput challengeBytes)
open NativeRootMessage (Digest)
open WhirSharedMachine (shared)
open WhirJointQueries (Seed Nonce seedPhase powInput afterNonce)
open WhirGroundQueries (seedProgram find nonce mine answer)
open WhirMachinePrefixes (powPass)
open WhirPowRetries (cycle)
open WhirConcreteV13Profile (profile)
open WhirHonestMining (win cap winner)
open WhirHonestLoop (Run)
open WhirProofRounds (request)
open WhirNativeFractionMeter (Log)
open OracleProgram (Program)
open TranscriptFrame (littleEndian)
open scoped Classical
noncomputable section

open WhirHonestLoop (join pure_run)
open WhirNativeFractionSearch (Search)
open WhirProofRounds (key afterPoint draw exchange Message)
open WhirHonestDraw (queries)
open WhirNativeFractionCosets (prover verifier both)
open WhirForkExecution (scalar)
open WhirSharedSumcheck (State folds gammaTag)
open WhirOodBinding (Edge pointTag put)
open WhirCosetEvaluation (value)
open WhirClaimWords (encode)
open WhirProofLoop (post challenges)
open WhirGoldFour (K)
open WhirHonestStage (generate)
open WhirNativeFractionQuadReplay (Replay)
open WhirHonestRound (Prefix)
variable {S R : Type} {q b k d t g : ℕ} (edge : Edge S R q b k d t g) (grind : g = 18)
    (pr : edge.profile = profile) (w : World) (r : ℕ) (s : State K) (a : ℕ → K)
    (pre : Input) (root : (ℕ → K) → Program Digest) (commit : (ℕ → K) → Digest)
    (checks : WhirHonestExecute.Result k) (digest : Digest) (z : K) (afterZ : Input)
    (id : Nonce) (gamma : K) (afterG : Input)
local notation "Source" => folds (List.ofFn (challenges (Prod.snd checks))) a
local notation "Start" => post k (Prod.snd checks) pre
local notation "Eval" => encode (value d Source z) (fun _ => false)
local notation "Msg" => Message.mk digest Eval id
local notation "Tr" => afterPoint profile r Msg afterZ
local notation "Draw" => queries w Tr id b t
local notation "Out" => WhirHonestStage.Result.mk
  (WhirProofLoop.Stage.mk (Prod.fst checks) Msg)
  (WhirProofLoop.Output.mk (Prod.snd checks) (WhirProofRounds.Reply.mk z Draw gamma afterG))

open WhirNativeFractionExchange (StageRun)

structure Completed (st : WhirHonestStage.Result k) (sender reader : Log) : Prop where
  generated : Run w (WhirHonestPostStage.program edge r 9 267 s a pre root) st sender
  direct : generate edge w r 9 s a pre commit st.stage.msg.nonce = some st
  inspected : Run w (exchange profile r 9 b t 18 st.stage.msg
    (post k st.out.trace pre)) st.out.reply reader
  accepted : Prefix w r 9 q edge s pre st.stage st.out

variable {quads hashes points attempts shifts : Log}

theorem digested {x : Digest} {v : Program Digest} {l : Log}
    (eq : WhirHonestAdaptivePlan.value v w = x) {u : Digest} (h : Run w (request v) u l) : u = x := by
  rw [← eq]
  unfold Run request at h
  rw [OracleProgram.run_bind,ObservationReplay.run_bind] at h
  exact (Option.some.inj (congrArg Prod.fst h)).symm

include grind pr in
theorem direct
    (ready : Replay w r (put s a) 0 pre checks quads)
    (issued : Run w (request (root Source)) digest hashes)
    (agrees : ∀ x, WhirHonestAdaptivePlan.value (root x) w = commit x)
    (picked : Run w (scalar profile 9 pointTag (key r ⟨digest,0,0⟩ Start)) (afterZ,z) points)
    (search : Search w (seedPhase Tr w).run.1 (cap 18 267) 0 (some id) attempts)
    (shift : Run w (scalar profile 9 gammaTag (Draw).post.input) (afterG,gamma) shifts) :
    Completed edge w r s a pre root commit Out
      (quads ++ (hashes ++ (points ++ (prover w Tr id t attempts ++ shifts))))
      (points ++ (verifier w Tr id t ++ shifts)) := by
  subst g
  obtain ⟨h1,h2,h3,h4⟩ := WhirNativeFractionExchange.complete edge pr w r s a pre root commit
    checks digest z afterZ id gamma afterG ready issued (digested w (agrees _) issued) picked search shift
  exact ⟨h1,h2,h3,h4⟩

open WhirHonestChain (Setup tree root3)

private theorem ofComputes {v : Program Digest} {x : Digest} {n : ℕ}
    (h : WhirHonestRootProgram.Computes w v x n) :
    WhirHonestAdaptivePlan.value v w = x := h.1

theorem extension (st : Setup) (round : ℕ) (x : ℕ → K) :
    WhirHonestAdaptivePlan.value (WhirHonestPostChain.root st edge round x) w = tree w st edge round x :=
  ofComputes w (WhirHonestPostChain.computedRoot st w edge round x)

theorem last (st : Setup) (aux : WhirOodBinding.Auxiliary S R q g) (x : ℕ → K) :
    WhirHonestAdaptivePlan.value (WhirHonestPostChain.finalRoot aux st x) w = root3 aux w st x :=
  ofComputes w (WhirHonestPostChain.computedFinal aux st w x)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExchangeReady
