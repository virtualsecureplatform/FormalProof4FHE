module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionChallenge

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSearch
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

def passed (w : World) (s : Seed) (i : ℕ) :=
  powPass (2^(24-18)) (sha512 (shared w) (cycle s i))

def test (w : World) (s : Seed) (i : ℕ) : Observation :=
  .hash (cycle s i) (List.ofFn (sha512 (shared w) (cycle s i)))

/-- The exact ordered sequence of attempted nonces. The hit, if any,
is included. An empty range produces no observations. -/
inductive Search (w : World) (s : Seed) : ℕ → ℕ → Option Nonce → Log → Prop
  | empty {i} : Search w s 0 i none []
  | hit {i q} (ok : passed w s i) : Search w s (q+1) i (some (nonce i)) [test w s i]
  | miss {i q out ls} (skip : ¬ passed w s i) (rest : Search w s q (i+1) out ls) :
      Search w s (q+1) i out (test w s i :: ls)

variable {w : World} {s : Seed} {i q : ℕ} {out : Option Nonce} {ls : Log}

theorem Search.trace (h : Search w s q i out ls) :
    (OracleProgram.run (WhirGroundQueries.find 18 s q i) (shared w)).run = (out,ls) := by
  induction h with
  | empty => rfl
  | hit ok =>
    unfold passed at ok
    simp only [WhirGroundQueries.find,OracleProgram.run,ObservationReplay.hash,
      ObservationReplay.run_bind,WriterT.run_mk,ok,ite_true]
    rfl
  | miss skip _ ih =>
    unfold passed at skip
    simp only [WhirGroundQueries.find,OracleProgram.run,ObservationReplay.hash,
      ObservationReplay.run_bind,WriterT.run_mk,skip,ite_false,ih]
    rfl

theorem Search.earliest (h : Search w s q i out ls) (bound : i+q ≤ 2^64) :
    (out = none → ls.length = q ∧ ∀ j, i ≤ j → j < i+q → ¬passed w s j) ∧
    (∀ n, out = some n → i ≤ n.val ∧ n.val < i+q ∧ i+ls.length = n.val+1 ∧
      passed w s n.val ∧ ∀ j, i ≤ j → j < n.val → ¬passed w s j) := by
  induction h with
  | empty => exact ⟨fun _ => ⟨rfl,fun j _ _ => by omega⟩,fun _ h => by cases h⟩
  | @hit i q ok =>
    refine ⟨(fun h => by cases h),?_⟩
    intro n e
    cases e
    have small : (nonce i).val = i := Nat.mod_eq_of_lt (by omega)
    rw [small]
    exact ⟨le_rfl,by omega,rfl,ok,fun j _ _ => by omega⟩
  | @miss i q out ls skip rest ih =>
    obtain ⟨exhausted,hit⟩ := ih (by omega)
    constructor
    · intro fail
      obtain ⟨len,prior⟩ := exhausted fail
      refine ⟨by rw [List.length_cons,len],?_⟩
      intro j lo hi
      by_cases eq : i = j
      · exact eq ▸ skip
      exact prior j (by omega) (by omega)
    · intro n eq
      obtain ⟨x,y,z,valid,prior⟩ := hit n eq
      refine ⟨by omega,by omega,by rw [List.length_cons]; omega,valid,?_⟩
      intro j lo hi
      by_cases eq : i = j
      · exact eq ▸ skip
      exact prior j (by omega) hi

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSearch
