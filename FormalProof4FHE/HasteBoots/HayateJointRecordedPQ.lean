module
public import FormalProof4FHE.HasteBoots.HayateJointRecorder

@[expose] public section
/-! Post-quantum bound for the public execution certificate.
Both transcripts share the same log and reversible query budget. -/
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

namespace Recorder
open Reversible (Output Whole)
open HayateWide.Reversible (probability)
variable [Fintype D] [Fintype χ] [Nonempty χ] {R : Type} [Fintype R] [DecidableEq R]
    (enc : χ ↪ Bytes) (tail : Setup → SetupTail)
    (out : ∀ a, Recorder D χ (Output D χ R) a m s)
    (adv : Setup → HayateWide.Reversible.Circuit (Experiment.Address D) χ PublicCoin.Response R)
    (q : ℕ)

def risk (dense : ℕ) :=
  mean fun a => probability (adv a) q ((out a).failed enc (tail a) dense)

omit [Nonempty χ] in
theorem reduction (one : m.independent) (two : s.independent) :
    risk enc tail out adv q dense ≤
    Reversible.risk enc tail (fun a => (out a).judge (tail a)) adv q dense := by
  refine HayateAverage.mono fun a => HayateAverage.mono fun t => HayateWave.mono ?_ _
  exact fun z h => included (out a) enc (tail a) z one two h

theorem pq128 (one : m.independent) (two : s.independent) (hq : q ≤ 2^64+2^40) :
    risk enc tail out adv q dense ≤ 1 / (2:ℝ)^128 :=
  (reduction enc tail out adv q one two).trans
    (Reversible.pq128 enc tail _ adv q hq).1

end Recorder
end Circuit.Replay

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
