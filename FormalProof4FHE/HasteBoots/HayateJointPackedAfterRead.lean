module
public import FormalProof4FHE.HasteBoots.HayateJointPackedPQ
public import FormalProof4FHE.HasteBoots.HayateWideAfter

@[expose] public section
/-! A total post-measurement readout, including malformed submissions. The event on reports depends only on the value measured at this output. -/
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

open TranscriptFrame (Frame Valid encodeMany)
theorem address (L : ℕ) : Nonempty (Outer L) := by
  let xs : List Frame := [⟨0,[],[]⟩,⟨4,[],[]⟩]
  have valid : ∀ x ∈ xs, TranscriptFrame.Valid x := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl) <;> unfold TranscriptFrame.Valid <;> decide +kernel
  suffices ∃ i, outer L i = encodeMany xs from ⟨this.choose⟩
  apply (on_outer _).mpr
  refine ⟨le_trans (b := 2^27) ?_ (Nat.le_add_right ..),?_⟩
  · unfold xs
    decide +kernel
  simp only [framed,HayateDomains.challenge,TranscriptFrame.decodeAll_encodeMany _ valid]
  unfold xs
  decide +kernel

def emptyReport (L : ℕ) (m : Rotation k) (s : Key k) : Report L m s :=
  ⟨fun _ => Classical.choice (address L),fun _ => Classical.choice (address L),0,0,[]⟩

def exposed (pk : HayateStatementWords.Key) (a : Setup) (t : PrefixTable L) (r : Report L m s) :=
  (cfg.record pk a (fun _ : Output L Unit => r)).failed (enc L) (Parameters.tail a) 8 t
    (.inl (.inl 0),())

omit [Fintype R] [DecidableEq R] in
theorem pointwise (out : Output L R → Report L m s) (z : Output L R) (t : PrefixTable L) :
    exposed cfg pk a t (out z) ↔
      (cfg.record pk a out).failed (enc L) (Parameters.tail a) 8 t z := Iff.rfl

theorem expose (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (h : falseAcceptance cfg pk a w r) :
    exposed cfg pk a (table L w) r := by
  let v := recorder cfg (fun _ => pk) (fun _ (_ : Output L Unit) => r)
  let pt : Output L Unit := (.inl (.inl 0),())
  exact Xof.included v 8 a w pt (Submitted.included v 8 a w pt
    (Deferred.included v 8 a w pt (Chained.included v limit a w pt
      (Packed.included _ _ _ limit a w pt h))))

end After

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
