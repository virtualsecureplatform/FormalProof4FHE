module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateBlock
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateCandidate

@[expose] public section
/-! A full pass through the chunks appends exactly the canonical candidates and updates the remaining count without wraparound. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Creation
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open HayateTape (Word)
open CanonicalByteMask (decode)
open Parameters (limb)
open Material (Data V bytes chunks file ok globals wordCall pieces)
variable (cap : V) (t : Supply) (x : Bytes) (n : ℕ)


theorem scan_path (ws : List Word) (enough : ws.length ≤ n) (fit : n ≤ 2^64) :
    ∃ k, Code.Path sampleVM Code.sampleSetup (scan cap t x n ws) k
      (work cap t (x ++ (Stream.keep ws).flatMap limb) (n-(Stream.keep ws).length)) := by
  induction ws generalizing x n with
  | nil =>
    simp only [Stream.keep,List.filterMap_nil,List.length_nil,Nat.sub_zero,
      List.flatMap_nil,List.append_nil]
    exact ⟨3,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  | cons w ws ih =>
    rw [List.length_cons] at enough
    cases n with
    | zero => omega
    | succ n =>
      by_cases good : decode w < goldilocksModulus
      · have yes : Stream.candidate w = some (decode w : Goldilocks) := by
          rw [Sampling.candidate_eq,ite_eq_left good]
        rw [Stream.cons_some yes,List.flatMap_cons,← List.append_assoc,List.length_cons,
          Nat.succ_sub_succ_eq_sub]
        obtain ⟨k,more⟩ := ih (x ++ limb (decode w : Goldilocks)) n (by omega) (by omega)
        exact ⟨12+k,(write_path cap t x n w ws good (by omega)).trans more⟩
      · have no : Stream.candidate w = none := by
          rw [Sampling.candidate_eq,ite_eq_right good]
        rw [Stream.cons_none no]
        obtain ⟨k,more⟩ := ih x (n+1) (by omega) fit
        exact ⟨8+k,(reject_path cap t x (n+1) w ws good).trans more⟩

theorem pass (fit : n+1 ≤ 2^64) :
    ∃ k, 0 < k ∧ Code.Path sampleVM Code.sampleSetup (work cap t x (n+1)) k
      (work cap (later t (request n)) (x ++ (accepted t (request n)).flatMap limb)
        (n+1-(accepted t (request n)).length)) := by
  obtain ⟨k,run⟩ := scan_path cap (later t (request n)) x (n+1) (first t (request n))
    (by rw [first_len]; exact request_bound _) fit
  exact ⟨12+k,by omega,(request_path cap t x n).trans run⟩

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
