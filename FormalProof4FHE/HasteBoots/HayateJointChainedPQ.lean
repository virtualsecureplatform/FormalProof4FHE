module
public import FormalProof4FHE.HasteBoots.HayateJointPaired

@[expose] public section
/-! PQ128 for a single recorded PBS timeline, including the
rotation circuit, both arbitrary opening byte strings, the returned
parent, and the intervening key-switch circuit. -/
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
open Circuit.Replay (PacketAt)
open WhirTableSlots (Tables)
open HayateConsistency (Log agrees)
open HayatePayload (Stream)
variable {a : Setup} {i : Fin 6} {goal : Circuit.Statement k → Prop} {role : Spec i k goal}



namespace Deferred

variable {main : Bool} {task : Spec (Vectors.index main) k goal}

open Submitted (hits)
open NativeBatch.Engine

namespace Chained

variable (adv : Setup → Long L n R) (log : ∀ a, OutputLog L R a m s) (q : ℕ)

def failure : Event L R := fun a w z =>
  let f := Reversible.draws (table L w)
  let v := log a
  ∃ keys : List (Hash L), keys.length ≤ 2^40 ∧ v.log f z = receipt w keys ∧
    ((v.judge (Parameters.tail a)).halted f z ∨
      ∃ (c : Circuit.Statement k) (page : Stream) (rotation switching : Bytes),
        verified v w z keys c page rotation switching ∧
        (HayateSecurity.fails c ∨ HayateExtractor.recover c = none))

omit [Fintype R] [DecidableEq R] in
theorem included (limit : 2^27 + L < TranscriptFrame.lengthLimit)
    (a : Setup) (w : World) (z : Output L R) (h : failure log a w z) :
    Deferred.failure log dense a w z := by
  obtain ⟨keys,cap,eq,failed⟩ := h
  refine ⟨keys,cap,eq,?_⟩
  rcases failed with stopped|⟨c,page,rot,sw,calls,wrong⟩
  · exact .inl stopped
  obtain ⟨one,two⟩ := replay (log a) (dense := dense) limit calls
  exact .inr ⟨c,page,rot,sw,one,two,wrong⟩

theorem envelope (limit : 2^27 + L < TranscriptFrame.lengthLimit)
    (one : m.independent) (two : s.independent) (hq : q ≤ 2^64+2^40) :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (failure log a w) (HayateWide.Reversible.run (adv a) (oracle L n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 := by
  obtain ⟨u,meas,point,cost⟩ := Deferred.envelope adv log 8 q one two hq
  exact ⟨u,meas,fun a w => (HayateWave.mono (included log limit (dense := 8) a w) _).trans
    (point a w),cost⟩

theorem sound (limit : 2^27 + L < TranscriptFrame.lengthLimit)
    (one : m.independent) (two : s.independent) (hq : q ≤ 2^64+2^40) :
    risk adv q (failure log) ≤ 1 / (2:ℝ)^128 :=
  (reduce adv log 8 q fun a w z h =>
    Xof.included log 8 a w z (Submitted.included log 8 a w z
      (Deferred.included log 8 a w z (included log limit a w z h)))).trans
      (pq128 adv log 8 q one two hq)

theorem protocol16 (b : HayateNative.Batch) (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.fused b g) (Spec.switching b h .fused))
    (limit : 2^27 + L < TranscriptFrame.lengthLimit)
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v) ≤ 1 / (2:ℝ)^128 :=
  sound adv v q limit (Spec.fused_independent b g) (Spec.switching_independent b h _) hq

theorem protocol17 (b : HayateNative.Batch) (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.prefixed b g) (Spec.switching b h .prefixed))
    (limit : 2^27 + L < TranscriptFrame.lengthLimit)
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v) ≤ 1 / (2:ℝ)^128 :=
  sound adv v q limit (Spec.prefixed_independent b g) (Spec.switching_independent b h _) hq

theorem one16 (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.single16 g) (Spec.singleSwitch h .fused))
    (limit : 2^27 + L < TranscriptFrame.lengthLimit)
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v) ≤ 1 / (2:ℝ)^128 :=
  sound adv v q limit (Spec.single16_independent g) (Spec.singleSwitch_independent h _) hq

theorem one17 (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.single17 g) (Spec.singleSwitch h .prefixed))
    (limit : 2^27 + L < TranscriptFrame.lengthLimit)
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v) ≤ 1 / (2:ℝ)^128 :=
  sound adv v q limit (Spec.single17_independent g) (Spec.singleSwitch_independent h _) hq

end Chained

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
