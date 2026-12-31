module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadStep

@[expose] public section
/-! A halted native command program can be read with increasing fuel. The accepted run pays for its actual list of calls regardless of how many local steps it takes. -/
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

open HayateWire (contents)
open HayateReaderProgram (Step atStep machine)
open HayateCallList (asked)
namespace Driver
variable {S : Type} {base : Option S} {p : HayateReaderProgram.Program (2^27+L) S}

variable {x : S} {xs : List Bytes}

def stopped (p : HayateReaderProgram.Program (2^27+L) S) (x : S) :=
  ∀ i, p i x = .pure (some x)

def reached (p : HayateReaderProgram.Program (2^27+L) S) (base : Option S)
    (w : World) (x : S) (xs : List Bytes) :=
  ∃ i, HayateXofReader.run (machine p) w base i = some x ∧ asked (machine p) w base i = xs

def execute (p : HayateReaderProgram.Program (2^27+L) S) (base : Option S) :
    Program L (Option S × List Bytes) := fun d u => loop p base d d u

def records (w : World) (d : ℕ) (p : HayateReaderProgram.Program (2^27+L) S)
    (base : Option S) (i : ℕ) (x : S) (xs : List Bytes) :=
  let u := (loop p base i).eval w d
  u.result (table L w) = (some x,xs) ∧ u.cost (table L w) ≤ xs.length

theorem freeze (endp : stopped p x) (seen : records w d p base n x xs) :
    records w d p base (n+1) x xs := by
  simp only [records,Program.eval] at seen ⊢
  rw [loop,Program.bind,Reads.result_bind,Reads.cost_bind,seen.1]
  simp only [atStep,endp n]
  change (some x,xs ++ []) = (some x,xs) ∧ _ + 0 ≤ xs.length
  rw [List.append_nil,add_zero]
  exact ⟨rfl,seen.2⟩

theorem execute_ok (path : reached p base w x xs) (endp : stopped p x) :
    (execute p base).Gives w (some x,xs) xs.length := by
  obtain ⟨i,pass,log⟩ := path
  have prior := loop_ok (show HayateXofReader.run (machine p) w base i ≠ none by
    rw [pass];exact Option.some_ne_none _)
  rw [pass,log] at prior
  filter_upwards [prior,eventually_ge_atTop i] with j seen le
  have more : ∀ n, i ≤ n → records w j p base n x xs := by
    intro n l
    induction n, l using Nat.le_induction with
    | base => exact seen
    | succ n _ ih => exact freeze endp ih
  exact more j le

end Driver

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
