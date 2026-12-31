module
public import FormalProof4FHE.HasteBoots.HayateJointSubmission

@[expose] public section
/-! PQ128 with both serialized projected PCS openings.
The parent checks, challenge order and registration are explicit.
Failure includes a sampler exception or an incorrect public result
or missing extraction. -/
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


variable (adv : Setup → Long L n R)
    (log : ∀ a, OutputLog L R a m s) (dense q : ℕ)

namespace Submitted

def failure : Event L R := fun a w z =>
  let f := Reversible.draws (table L w)
  let v := log a
  ∃ keys : List (Hash L), keys.length ≤ 2^40 ∧ v.log f z = receipt w keys ∧
    ((v.judge (Parameters.tail a)).halted f z ∨
      ∃ (c : Circuit.Statement k) (page : Stream) (rotation switching : Bytes),
        run true v.rot v.first w z dense (v.mainDraws z) keys c page rotation ∧
        run false v.sw v.second w z dense (v.keyDraws z) keys c page switching ∧
        (HayateSecurity.fails c ∨ HayateExtractor.recover c = none))

omit [Fintype R] [DecidableEq R] in
theorem included (a : Setup) (w : World) (z : Output L R) (h : failure log dense a w z) :
    Xof.failure log dense a w z := by
  obtain ⟨keys,cap,record,problem⟩ := h
  refine ⟨keys,cap,record,?_⟩
  rcases problem with halt|⟨c,page,_,_,left,right,wrong⟩
  · exact .inl halt
  exact .inr ⟨c,page,accepted_bytes left,accepted_bytes right,wrong⟩

theorem envelope (one : m.independent) (two : s.independent) (hq : q ≤ 2^64+2^40) :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (failure log dense a w) (HayateWide.Reversible.run (adv a) (oracle L n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 :=
  by
    obtain ⟨u,meas,point,cost⟩ := Xof.envelope adv log dense q one two hq
    exact ⟨u,meas,fun a w => (HayateWave.mono (included log dense a w) _).trans (point a w),cost⟩

theorem sound (one : m.independent) (two : s.independent) (hq : q ≤ 2^64+2^40) :
    risk adv q (failure log dense) ≤ 1 / (2:ℝ)^128 :=
  (reduce adv log dense q fun a w z h =>
    Xof.included log dense a w z (included log dense a w z h)).trans (pq128 adv log dense q one two hq)

theorem protocol16 (b : HayateNative.Batch) (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.fused b g) (Spec.switching b h .fused))
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v dense) ≤ 1 / (2:ℝ)^128 :=
  sound adv v dense q (Spec.fused_independent b g) (Spec.switching_independent b h _) hq

theorem protocol17 (b : HayateNative.Batch) (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.prefixed b g) (Spec.switching b h .prefixed))
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v dense) ≤ 1 / (2:ℝ)^128 :=
  sound adv v dense q (Spec.prefixed_independent b g) (Spec.switching_independent b h _) hq

theorem one16 (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.single16 g) (Spec.singleSwitch h .fused))
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v dense) ≤ 1 / (2:ℝ)^128 :=
  sound adv v dense q (Spec.single16_independent g) (Spec.singleSwitch_independent h _) hq

theorem one17 (g h : ℕ)
    (v : ∀ a, OutputLog L R a (Spec.single17 g) (Spec.singleSwitch h .prefixed))
    (hq : q ≤ 2^64+2^40) : risk adv q (failure v dense) ≤ 1 / (2:ℝ)^128 :=
  sound adv v dense q (Spec.single17_independent g) (Spec.singleSwitch_independent h _) hq

end Submitted
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
