module
public import FormalProof4FHE.HasteBoots.HayateJointRegistered
public import FormalProof4FHE.HasteBoots.HayateJointReversible
public import FormalProof4FHE.HasteBoots.HayateJournal

@[expose] public section
/-! One measured output supplies both roles, their challenge
addresses and the oracle receipt. The recorder has a total definition
even for malformed and oversized submissions. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open Wire (Bytes)
open Wire.Replay (Names SetupTail)
open HayateConsistency (agrees)
open HayateAverage (mean)
open HayatePayload (Stream)
open HayateGoldSix (K)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace Circuit.Replay
variable {D χ W : Type} [DecidableEq D] [DecidableEq χ] {a : Setup}
    {k dense : ℕ} {m : Rotation k} {s : Key k}

structure Recorder (D χ W : Type) (a : Setup) (m : Rotation k) (s : Key k) where
  rot : m.Scanner a D
  sw : s.Scanner a D
  first : W → Fin m.schedule.length → D
  second : W → Fin s.schedule.length → D
  mainDraws : W → Names
  keyDraws : W → Names
  log : Experiment.Table D → W → HayateConsistency.Log χ

namespace Recorder

variable (v : Recorder D χ W a m s) (enc : χ ↪ Bytes) (tail : SetupTail)
    (f : Experiment.Table D) (z : W)

def judge : Judge D χ W a m s where
  main := v.rot.reader tail v.first
  key := v.sw.reader tail v.second
  rotNames := v.mainDraws
  swNames := v.keyDraws
  log t u := HayateJournal.trim (v.log t u)
  cap t u := HayateJournal.bounded (v.log t u)

def passed (dense : ℕ) (c : Statement k) :=
  (v.log f z).length ≤ 2^40 ∧
    ∃ page : Stream,
      v.rot.checked tail v.first enc f z dense (v.mainDraws z) (v.log f z) c page ∧
      v.sw.checked tail v.second enc f z dense (v.keyDraws z) (v.log f z) c page

theorem recorded (small : (v.log f z).length ≤ 2^40) :
    (v.judge tail).log f z = v.log f z := List.take_of_length_le small

theorem admit {c : Statement k} (one : m.independent) (two : s.independent)
    (ok : v.passed enc tail f z dense c) :
    (v.judge tail).accepts enc tail f z dense c := by
  obtain ⟨small,page,h,g⟩ := ok
  unfold Judge.accepts
  rw [recorded v tail f z small]
  exact ⟨page,Spec.Scanner.admit one h,Spec.Scanner.admit two g⟩

def failed (dense : ℕ) (t : Reversible.Whole D χ) (z : W) :=
  let f := Reversible.draws t
  let h := Reversible.hashes t
  agrees (v.log f z) h ∧ (v.log f z).length ≤ 2^40 ∧
    ((v.judge tail).halted f z ∨
      ∃ c, v.passed enc tail f z dense c ∧
        (HayateSecurity.fails c ∨ HayateExtractor.recover c = none))

theorem included (one : m.independent) (two : s.independent)
    {t : Reversible.Whole D χ} (h : v.failed enc tail dense t z) :
    (v.judge tail).actual enc tail dense (Reversible.draws t) (Reversible.hashes t) z := by
  obtain ⟨record,small,bad⟩ := h
  refine ⟨?_,by rw [v.recorded tail _ z small]; exact record⟩
  rcases bad with halt|⟨c,ok,problem⟩
  · exact .inl halt
  exact .inr ⟨c,v.admit enc tail _ z one two ok,
    problem.elim id (HayateExtractor.failure c).mp⟩

end Recorder
end Circuit.Replay

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
