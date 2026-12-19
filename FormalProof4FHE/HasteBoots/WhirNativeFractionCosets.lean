module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMining

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionCosets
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
open WhirNativeFractionSearch (Search test)
open WhirNativeFractionChallenge (asked challenge postSize)
open WhirNativeFractionMining (seeds mined found)
open WhirProofRounds (Queries draw)
open WhirProofProgram (ensure)
open WhirHonestDraw (queries Valid)
open WhirHonestMining (program)
open WhirForkExecution (next scalar)
open WhirSharedSumcheck (gammaTag)
variable (w : World) (tr : Transcript) (id : Nonce) (bits num : ℕ)
local notation "Tag" => utf8 "WHIR coset queries v1"
local notation "S" => WhirGroundQueries.answer (WhirGroundQueries.seedProgram tr) w

def draws := asked w (afterNonce S id) Tag (num*8)

def prover (ls : Log) := (seeds w tr ++ ls) ++ draws w tr id num

def verifier :=
  seeds w tr ++ ([test w S id.val] ++ draws w tr id num)

theorem produce {ls : Log} (h : Search w S (cap 18 267) 0 (some id) ls) :
    Run w (program 18 267 tr bits num) (id,queries w tr id bits num) (prover w tr id num ls) := by
  unfold program prover
  rw [← List.append_nil (draws w tr id num)]
  exact join (mined (tr := tr) h)
    (join (challenge w (afterNonce S id) Tag (num*8)) (pure_run _ _))

theorem verifyDraw (h : Valid w tr id 18) :
    Run w (draw tr id 18 bits num) (queries w tr id bits num) (verifier w tr id num) := by
  unfold draw verifier
  have attempts :
      Run w (WhirProofProgram.hash (powInput S id)) (sha512 (shared w) (powInput S id))
        [test w S id.val] := by
    have eq : cycle S id.val = powInput S id :=
      congrArg (powInput S) (Fin.ext (Nat.mod_eq_of_lt id.isLt))
    rw [test,eq]
    rfl
  refine join (challenge w tr (utf8 "WHIR PoW seed v1") 32) (join attempts ?_)
  unfold ensure
  split
  · rw [← List.append_nil (draws w tr id num)]
    exact join (challenge w (afterNonce S id) Tag (num*8)) (pure_run _ _)
  · rename_i invalid
    exact (invalid h).elim

theorem both {ls : Log} (h : Search w S (cap 18 267) 0 (some id) ls) :
    Run w (program 18 267 tr bits num) (id,queries w tr id bits num) (prover w tr id num ls) ∧
    Run w (draw tr id 18 bits num) (queries w tr id bits num) (verifier w tr id num) :=
  ⟨produce w tr id bits num h,verifyDraw w tr id bits num (found (tr := tr) h).2.2.1⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionCosets
