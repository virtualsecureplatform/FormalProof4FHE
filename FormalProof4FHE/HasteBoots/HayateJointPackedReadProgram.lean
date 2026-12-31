module
public import FormalProof4FHE.HasteBoots.HayateJointPackedAfterLimit
public import FormalProof4FHE.HasteBoots.HayateReaderProgram

@[expose] public section
/-! Adaptive operations on the native verifier. Each success must stabilize on all sufficiently long answer prefixes, with a bound on oracle calls. -/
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
abbrev RawStream := HayateXofReader.Stream
namespace Adaptive
variable {D E U V : Type} {d n j t : ℕ} {w : World}

abbrev Program (L : ℕ) (D : Type) :=
  ∀ d, Single.Xof.Tails L d → Reads (Address L) Response D

namespace Program

def done (x : D) : Program L D := fun _ _ => .done x

def bind (p : Program L D) (f : D → Program L E) : Program L E :=
  fun d u => (p d u).bind fun x => f x d u

def map (p : Program L D) (f : D → E) : Program L E := p.bind fun x => done (f x)

def eval (p : Program L D) (w : World) (d : ℕ) := p d (Single.Xof.suffix L d w)

def Gives (p : Program L D) (w : World) (x : D) (n : ℕ) :=
  ∀ᶠ d in atTop, (p.eval w d).result (table L w) = x ∧ (p.eval w d).cost (table L w) ≤ n

theorem pure (x : D) : Gives (L := L) (done x) w x 0 :=
  Eventually.of_forall fun _ => ⟨rfl,le_rfl⟩

variable {p : Program L D} {x : D} {y : E}

theorem Gives.weaken (ok : p.Gives w x n) (h : n ≤ j) : p.Gives w x j :=
  ok.mono fun _ pass => ⟨pass.1,pass.2.trans h⟩

theorem Gives.bind {f : D → Program L E} (ok : p.Gives w x n) (next : (f x).Gives w y j) :
    (p.bind f).Gives w y (n+j) := by
  filter_upwards [ok,next] with i step last
  simp only [eval,Program.bind,Reads.result_bind,Reads.cost_bind] at step last ⊢
  rw [step.1]
  exact ⟨last.1,Nat.add_le_add step.2 last.2⟩

theorem Gives.map (f : D → E) (ok : p.Gives w x n) :
    (p.map f).Gives w (f x) n :=
  ok.bind (f := fun z => done (f z)) (pure (f x))

end Program

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
