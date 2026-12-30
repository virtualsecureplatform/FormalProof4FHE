module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateMachine

@[expose] public section
/-! One rejection consumes exactly one input word. A successful candidate additionally writes the original eight bytes and decrements the unsigned counter. -/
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
variable (w : Word) (ws : List Word)

def tested (pc : ℕ) : Entry :=
  let e := scan cap t x n ws
  ⟨pc,(37,bytes (wordBytes w))::e.live,e.state⟩

theorem test_path :
    Code.Path sampleVM Code.sampleSetup (scan cap t x n (w::ws)) 6
      (tested cap t x n w ws (if decode w < goldilocksModulus then 35 else 36)) := by
  intro b
  let e := scan cap t x n (w::ws)
  let m := e.before sampleVM Code.sampleSetup b 2
  have step : sampleVM.run Code.sampleSetup (e.start b) 3 =
      Code.resume 40 32
        (some ((if (wordBytes w).length = 8 then ok (bytes (wordBytes w)) else Material.error),m)) := rfl
  rw [show 6 = 3+3 by rfl,Machine.run_add,step,ite_eq_left (word_len w),← read_word]
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  let u := TranscriptFrame.fromLittleEndian (wordBytes w)
  change (if decide (u < goldilocksModulus) then 35 else 36) =
    (if u < goldilocksModulus then 35 else 36)
  simp

theorem reject_path (bad : ¬ decode w < goldilocksModulus) :
    Code.Path sampleVM Code.sampleSetup (scan cap t x n (w::ws)) 8 (scan cap t x n ws) := by
  have step := test_path cap t x n w ws
  rw [ite_eq_right bad] at step
  refine step.trans (k := 2) ?_
  intro b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write_path (good : decode w < goldilocksModulus) (fit : n < 2^64) :
    Code.Path sampleVM Code.sampleSetup (scan cap t x (n+1) (w::ws)) 12
      (scan cap t (x ++ limb (decode w : Goldilocks)) n ws) := by
  have step := test_path cap t x (n+1) w ws
  rw [ite_eq_left good] at step
  rw [emit w good]
  refine step.trans (k := 6) ?_
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,trivial⟩
  change Cell.word ((n+1+2^64-1) % 2^64) = (Cell.word n : V)
  rw [show n+1+2^64-1 = n+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt fit]

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
