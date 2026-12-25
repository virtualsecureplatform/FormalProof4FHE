module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSearch
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMining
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

open WhirNativeFractionSearch (Search passed test)
open WhirNativeFractionChallenge (asked)
variable {w : World} {tr : Transcript} {out : Option Nonce} {ls : Log}

def seeds (w : World) (tr : Transcript) := asked w tr (utf8 "WHIR PoW seed v1") 32

theorem mined (h : Search w (seedPhase tr w).run.1 (cap 18 267) 0 out ls) :
    Run w (request (win 18 267 tr)) ((seedPhase tr w).run.1,out) (seeds w tr ++ ls) := by
  have eq : (OracleProgram.run (seedProgram tr) (shared w)).run =
      ((seedPhase tr w).run.1,seeds w tr) := rfl
  rw [Run,request,win,mine]
  simp only [OracleProgram.run_bind,ObservationReplay.run_bind,eq,h.trace,OracleProgram.run,
    CanonicalTranscriptSampler.run_pure,List.append_nil]

def cost (l : Log) (f : ℕ → ℕ → ℕ) :=
  (l.map (fun x => match x with
    | .hash a b => f a.length b.length
    | _ => 0)).sum

theorem hashes {s : Seed} {i q : ℕ} (h : Search w s q i out ls) (len : s.1.length = 32)
    (f : ℕ → ℕ → ℕ) : cost ls f = ls.length * f 51 64 := by
  have len' (j : ℕ) : (cycle s j).length = 51 := by
    simp only [cycle,powInput,List.length_append,TranscriptFrame.littleEndian_length,len]
    rfl
  induction h with
  | empty => simp [cost]
  | hit _ =>
    simp only [cost,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,test,List.length_ofFn,len',Nat.zero_add,one_mul,Nat.add_zero]
  | miss _ _ ih =>
    unfold cost at *
    simp only [List.length_cons,List.map_cons,List.sum_cons,test,List.length_ofFn,len',
      ih,Nat.succ_mul,add_comm]

theorem found {n : Nonce}
    (h : Search w (seedPhase tr w).run.1 (cap 18 267) 0 (some n) ls) :
    n.val < cap 18 267 ∧ ls.length = n.val+1 ∧ WhirHonestDraw.Valid w tr n 18 ∧
      ∀ j < n.val, ¬ passed w (seedPhase tr w).run.1 j := by
  obtain ⟨_,lt,len,ok,skip⟩ := (h.earliest (by decide)).2 n rfl
  have id : nonce n.val = n := Fin.ext (Nat.mod_eq_of_lt n.isLt)
  change powPass _ (sha512 (shared w) (powInput _ (nonce n.val))) at ok
  rw [id] at ok
  rw [zero_add] at lt len
  exact ⟨lt,len,ok,fun j hj => skip j (Nat.zero_le _) hj⟩

theorem exhausted (h : Search w (seedPhase tr w).run.1 (cap 18 267) 0 none ls) :
    ls.length = cap 18 267 ∧ ¬WhirHonestMining.Good 18 267 w := by
  obtain ⟨len,_⟩ := (h.earliest (by decide)).1 rfl
  refine ⟨len,?_⟩
  intro good
  refine good ⟨(seedPhase tr w).run.1,WhirNativeFractionChallenge.outputSize _ _ _ _,
    (WhirGroundQueries.failed 18 tr _ w).mp ?_⟩
  rw [WhirGroundQueries.answer_eq]
  exact congrArg Prod.fst h.trace

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMining
