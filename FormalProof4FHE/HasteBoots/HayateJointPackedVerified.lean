module
public import FormalProof4FHE.HasteBoots.HayateJointPackedBill

@[expose] public section
/-! The scheduled readers reconstruct the successful rotation and switching verifiers on the original byte strings. -/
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

variable {cfg : Suite m s} {r : Report L m s}

namespace Pair
variable {e : Pair cfg a w} (pass : e.Checked pk r claim xs bs bs') (log : e.Recorded pk r)

omit [Fintype R] [DecidableEq R] in
theorem verified_of_pair {out : Output L R → Report L m s}
    (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (done : e.Checked pk (out z) claim xs bs bs') (auth : e.Recorded pk (out z)) :
    verified (cfg.record pk a out) w z (out z).keys (normal cfg.version claim) xs bs bs' := by
  let p := cfg.left.reader L a cfg.small pk 0
  let u := cfg.right.reader L a cfg.small pk m.schedule.length
  let keys := (out z).keys
  have start : CircuitFlow.Ready L (enc L) (receipt w keys)
      (HayateFlow.start e.app e.profile) p.offset (slot true) :=
    CircuitFlow.ready_start e.app e.profile done.fit done.main
  have setup := done.authentic auth
  have left := done.rotation.transition setup auth.roles.1 start
  have ready := (transition.record (ns := fun t => (out t).first) (z := z)
    (main := true) (task := m) (a := a) (rc := p) (dense := 8) left limit start).2
  change CircuitFlow.Ready L (enc L) (receipt w keys) e.left.finish
    (0 + m.schedule.length) (slot false) at ready
  rw [Nat.zero_add] at ready
  have right := done.switching.transition (off := m.schedule.length) setup auth.roles.2 ready
  refine ⟨p,u,e.app,e.profile,e.left.finish,e.right.finish,rfl,rfl,rfl,rfl,
    done.fit,done.main,?_,?_⟩
  · change transition true p (out z).first w (out z).leftNames _ _ _ _ _ _
    rw [auth.left]
    exact left
  change transition false u (out z).second w (out z).rightNames _ _ _ _ _ _
  rw [auth.right]
  exact right

end Pair

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
