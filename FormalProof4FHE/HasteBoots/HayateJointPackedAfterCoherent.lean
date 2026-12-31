module
public import FormalProof4FHE.HasteBoots.HayateJointPackedAfterRead

@[expose] public section
/-! Append an adaptive classical verifier to the measured prover. On acceptance the original post-measurement event is bounded pointwise in the oracle. -/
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

open HayateWide (Reads)
open Single (Extra)
open HayateDesign (Good checked_setup)
namespace After

variable (cfg : Suite m s) (key : Setup → HayateStatementWords.Key)

abbrev Tree (L : ℕ) (m : Rotation k) (s : Key k) := Reads (Address L) Response (Report L m s)
abbrev Review (L : ℕ) (R : Type) (m : Rotation k) (s : Key k) :=
  Setup → Extra → Output L R → Tree L m s

variable (check : Review L R m s) (adv : Setup → Long L n R) (q : ℕ)

def test (a : Setup) : Test L R := fun u t z =>
  let p := check a u z
  p.cost t ≤ 2^40 ∧ exposed cfg (key a) a t (p.result t)

def experiment : Event L R := fun a w z =>
  let p := check a (Single.Xof.extra w) z
  p.cost (table L w) ≤ 2^40 ∧ falseAcceptance cfg (key a) a w (p.result (table L w))

omit [Fintype R] [DecidableEq R] in
theorem included (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (a : Setup) (w : World) (z : Output L R) (h : experiment cfg key check a w z) :
    test cfg key check a (Single.Xof.extra w) (table L w) z :=
  ⟨h.1,expose cfg limit h.2⟩

theorem compare {Y : Type} {f : Fintype Y} {u v : Y → ℝ} (h : ∀ y, u y ≤ v y) :
    @mean Y f u ≤ @mean Y f v := @HayateAverage.mono Y f u v h

theorem fixed (a : Setup) (p : Prover L R) (u : Extra)
    (ok : Good liveRoots a) (hq : q ≤ 2^64) :
    probability p q (test cfg key check a u) ≤ Experiment.total (2*(q+2^40)) := by
  let init := check a u
  let base : Address L := .inl (.inl 0)
  obtain ⟨V,fin,dec,c,out,same⟩ := HayateWide.Reversible.realizes p q init base (2^40)
  let read := fun z => HayateWide.Reversible.report (emptyReport L m s) (out z)
  let v := cfg.record (key a) a read
  have bound := Reversible.fixed (enc L) (Parameters.tail a)
    (v.judge (Parameters.tail a)) c (dense := 8) ok (q := q+2^40) (by omega)
  refine le_trans ?_ bound
  unfold probability
  apply compare
  intro t
  refine le_trans (HayateWide.Reversible.accepted p q init base same
    (emptyReport L m s) t (test cfg key check a u t) (exposed cfg (key a) a t)
      (fun _ h => h)) ?_
  exact HayateWave.mono (fun z h => v.included (enc L) (Parameters.tail a) z
    cfg.left.independent cfg.right.independent ((pointwise cfg read z t).mp h)) _

end After

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
