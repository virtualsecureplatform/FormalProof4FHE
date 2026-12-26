module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionCosets

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExchange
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
variable {S R : Type} {q b k d t : ℕ} (edge : Edge S R q b k d t 18)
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

structure StageRun (st : WhirHonestStage.Result k) (sender reader : Log) : Prop where
  generated : Run w (WhirHonestPostStage.program edge r 9 267 s a pre root) st sender
  direct : generate edge w r 9 s a pre commit st.stage.msg.nonce = some st
  inspected : Run w (exchange profile r 9 b t 18 st.stage.msg
    (post k st.out.trace pre)) st.out.reply reader
  accepted : Prefix w r 9 q edge s pre st.stage st.out

variable {quads hashes points attempts shifts : Log}

include pr in
theorem complete
    (ready : Replay w r (put s a) 0 pre checks quads)
    (issued : Run w (request (root Source)) digest hashes)
    (bound : digest = commit Source)
    (picked : Run w (scalar profile 9 pointTag (key r ⟨digest,0,0⟩ Start)) (afterZ,z) points)
    (search : Search w (seedPhase Tr w).run.1 (cap 18 267) 0 (some id) attempts)
    (shift : Run w (scalar profile 9 gammaTag (Draw).post.input) (afterG,gamma) shifts) :
    StageRun edge w r s a pre root commit Out
      (quads ++ (hashes ++ (points ++ (prover w Tr id t attempts ++ shifts))))
      (points ++ (verifier w Tr id t ++ shifts)) := by
  obtain ⟨send,receive⟩ := both w Tr id b t search
  have checked : Run w (exchange profile r 9 b t 18 Msg Start)
      ⟨z,Draw,gamma,afterG⟩ (points ++ (verifier w Tr id t ++ shifts)) := by
    rw [← List.append_nil shifts]
    exact join picked (join receive (join shift (pure_run _ _)))
  refine ⟨?_,?_,checked,?_⟩
  · rw [WhirHonestPostStage.program,pr,← List.append_nil shifts]
    exact join ready.generated (join issued (join picked (join send (join shift (pure_run _ _)))))
  · simp only [generate,pr,Option.bind_eq_some_iff,Option.some.injEq]
    refine ⟨checks,ready.writer,?_⟩
    rw [← bound]
    exact ⟨(afterZ,z),congrArg Prod.fst picked,Draw,congrArg Prod.fst receive,
      (afterG,gamma),congrArg Prod.fst shift,rfl⟩
  · unfold Prefix
    rw [pr]
    exact ⟨congrArg Prod.fst ready.accepted,congrArg Prod.fst checked⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExchange
