module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteMined

@[expose] public section
/-! Verify each registered main wire from its source rows and bounded mining history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteSupply
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirStageReader (Spec Message)
open WhirLiftCache (Groups)
open WhirMainInner (Readers)
open WhirHonestCompleteColumns (Data)
open WhirHonestCompleteMain (Trace edge wire verified)
open WhirHonestCompleteSchedule (mine bounded price)
open WhirHonestCompleteMined (mined)
open WhirHonestCompleteClear (Safe)
open WhirHonestCompleteHead (Source)
open WhirHonestMining (Good)
open WhirSharedMachine (shared history)
open WhirMultiProof (extValue)
noncomputable section

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (G : Groups m r) (src : Data G)
    (a : ℕ → K)

    (w : World)

def covered (log : List Observation) :=
  (OracleProgram.run (mine pr grind base ctx fuel spec msg G src a) (shared w)).run.2.Sublist log

theorem fits (f bits : ℕ) (small : f ≤ 64) (diff : bits = 17 ∨ bits = 18) :
    price f bits ≤ 2^29 := by
  unfold price WhirHonestCompleteSearch.cost WhirHonestMining.cap
  rcases diff with rfl|rfl <;> omega

theorem own (small : fuel ≤ 64) :
    covered pr grind base ctx fuel spec msg G src a w
      (history OracleProgramMachine.step (2^46) (mine pr grind base ctx fuel spec msg G src a) w).2 := by
  let p := mine pr grind base ctx fuel spec msg G src a
  have le : (OracleProgram.run p (shared w)).run.2.length ≤ 2^46 :=
    (bounded pr grind base ctx fuel spec msg G src a w).trans
      ((fits _ _ small grind).trans (by decide))
  unfold covered history
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data p (shared w) _).1,
    List.take_of_length_le le]

variable (log : List Observation) (data : WhirMainWire.Wire G)

def Issued := ∃ (d : Data G) (row : ℕ → K) (otp : WhirMultiProof.Quartic) (veil : Fin 228 → WhirMultiProof.Quartic),
  (msg.suffix = WhirVeilOffsets.suffix otp veil ∧ msg.rhs = extValue otp) ∧
  covered pr grind base ctx fuel spec msg G d row w log ∧
  ∀ tr, answer (mine pr grind base ctx fuel spec msg G d row) w = some tr →
    Source (edge pr grind base) w ctx pr spec msg G d row tr.x ∧
    data = wire pr grind base w ctx spec msg G d row tr otp veil

theorem accepted (pos : 0 < fuel) (safe : Safe pr fuel w log) (good : Good g 267 w)
    (ok : Issued pr grind base ctx fuel spec msg G w log data) :
    answer (WhirMainWire.verify ctx fuel pr grind base spec msg G data) w = some () := by
  obtain ⟨d,row,otp,veil,frame,sub,given⟩ := ok
  obtain ⟨tr,found,_,built,nz⟩ := mined pr grind base ctx fuel spec msg G d row w log pos safe good sub
  obtain ⟨source,rfl⟩ := given tr found
  exact verified pr grind base w ctx fuel spec msg G d row tr otp veil frame source built nz

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteSupply
