module
public import FormalProof4FHE.HasteBoots.HayateJointLongQuery
public import FormalProof4FHE.HasteBoots.HayateJointRecordedPQ

@[expose] public section
/-! Bound the actual random byte-stream experiment using one
shared oracle, even when a reversible query reads more than the
verified prefix. The extra bytes need not be fresh between calls. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay
open PublicCoin (Response)
open InputIndexedOracle (World Byte law shake)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open Circuit.Replay
open HayateWide.Reversible (run probability)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace ByteOracle.Xof
variable {L n q k dense : ℕ} {m : Rotation k} {s : Key k}
    {R : Type} [Fintype R] [DecidableEq R]

abbrev OutputLog (L : ℕ) (R : Type) (a : Setup) (m : Rotation k) (s : Key k) :=
  Recorder (Outer L) (Hash L) (Output L R) a m s

variable (adv : Setup → Long L n R)
    (log : ∀ a, OutputLog L R a m s) (dense q : ℕ)

def bad (a : Setup) : Test L R := fun _ =>
  (log a).failed (enc L) (Parameters.tail a) dense

def upper := mean fun a => chance (adv a) q (bad log dense a)

theorem upper_eq :
    upper adv log dense q = ∫ w, Recorder.risk (enc L) Parameters.tail log
      (fun a => shorten (adv a) (Single.Xof.suffix L n w)) q dense ∂law :=
  setup q adv (bad log dense)

theorem pq128 (one : m.independent) (two : s.independent) (hq : q ≤ 2^64+2^40) :
    upper adv log dense q ≤ 1 / (2:ℝ)^128 := by
  rw [upper_eq]
  exact Single.Xof.int_le _ (Single.Xof.measurable_suffix L n)
    (fun u => Recorder.risk (enc L) Parameters.tail log
      (fun a => shorten (adv a) u) q dense)
    (fun _ => Recorder.pq128 _ _ _ _ _ one two hq)

abbrev Event (L : ℕ) (R : Type) := Setup → World → Output L R → Prop

def risk (e : Event L R) :=
  mean fun a => ∫ w, mass (cut (e a w) (run (adv a) (oracle L n w) q)) ∂law

theorem reduce {e : Event L R}
    (included : ∀ a w z, e a w z → bad log dense a (Single.Xof.extra w) (table L w) z) :
    risk adv q e ≤ upper adv log dense q := by
  apply HayateAverage.mono
  intro a
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
      HayateWave.nonneg _) (integrable (adv a) q (bad log dense a)) ?_
  exact Filter.Eventually.of_forall fun w => HayateWave.mono (included a w) _

end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
