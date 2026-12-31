module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadCost

@[expose] public section
/-! A prover supplies the two circuit programs and their proof bytes. The verifier recomputes every challenge address, projected draw name and hash receipt. -/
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

namespace Packed
open Notice (RoleReader Execution)
open Notice.Headers (Session)
open NativeBatch
open NativeBatch.Engine.Context (scanner)
open HayateLocations (Version)
open HayatePublicClaim (normal)
variable {pk : HayateStatementWords.Key} {w : World} {z : Output L R}
    {claim : Circuit.Statement k} {xs : Stream} {bs bs' : Bytes}
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open HayateWide (Reads)
open Filter
open Single (Extra)
namespace Adaptive
variable {D E U V : Type} {d n j t : ℕ} {w : World}

variable {cfg : Suite m s}
namespace Submission
variable (b : Submission L m s D E) {e : Pair cfg a w}

variable (cfg : Suite m s) (key : Setup → HayateStatementWords.Key)
    (submit : Setup → Output L R → Submission L m s D E)
    (adv : Setup → Long L n R) (q : ℕ)

def accepts (pk : HayateStatementWords.Key) (a : Setup) (w : World) (claim : Circuit.Statement k) :=
  ∃ (page : Stream) (rotation switching : Bytes) (call : Pair cfg a w),
    call.Checked pk (shown L call []) claim page rotation switching ∧
    b.Ran call rotation switching ∧ allowed call pk

def failure : Event L R := fun a w z =>
  ∃ c, (submit a z).accepts cfg (key a) a w c ∧ wrong c

def checks : After.Readers L R m s :=
  fun d u a _ z => (submit a z).execute a (key a) d u

omit [Fintype R] [DecidableEq R] in
theorem covered (limit : 2^27 + L < TranscriptFrame.lengthLimit) :
    After.covered cfg key (checks key submit) (failure cfg key submit) := by
  intro a w z h
  obtain ⟨c,⟨page,rot,sw,e,pass,ran,bound⟩,bad⟩ := h
  have seen := ran.exposed pass limit bound bad
  have read := (ran.result pass limit).weaken bound
  filter_upwards [read] with d ok
  refine ⟨ok.2,?_⟩
  change falseAcceptance cfg (key a) a w
    ((((submit a z).execute a (key a)).eval w d).result (table L w))
  rw [ok.1]
  exact seen

theorem envelope (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64) :
    ∃ u : Setup → World → ℝ, (∀ a, Integrable (u a) law) ∧
    (∀ a w, mass (cut (failure cfg key submit a w)
      (HayateWide.Reversible.run (adv a) (oracle L n w) q)) ≤ u a w) ∧
    (mean fun a => ∫ w, u a w ∂law) ≤ 1 / (2:ℝ)^128 :=
  After.unbounded_envelope cfg key (checks key submit) adv q limit hq (covered cfg key submit limit)

theorem sound (limit : 2^27+L < TranscriptFrame.lengthLimit) (hq : q ≤ 2^64) :
    risk adv q (failure cfg key submit) ≤ 1 / (2:ℝ)^128 :=
  After.unbounded cfg key (checks key submit) adv q limit hq (covered cfg key submit limit)

end Submission

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
