module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadStream

@[expose] public section
/-! The hash, projected-coin, and circuit queries use one address space. Separate the verifier’s address-range checks from the correctness of any read output. -/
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

def access (L : ℕ) (extra : Extra) : Access (Address L) Response where
  digest x := if h : ∃ k, enc L k = x then
    .ask (.inr h.choose) fun v => .done (Single.divide v).1
    else .done 0
  challenge d := .ask (.inl (.inl d)) fun v => .done (v,extra d v)
  hash_cost _ _ := by split <;> simp [Reads.cost]
  draw_cost _ _ := le_rfl

def reader (L : ℕ) (w : World) := access L (Single.Xof.extra w)

theorem read_hash (x : Hash L) :
    (reader L w).hash (table L w) (enc L x) = Single.Xof.hash w (enc L x) := by
  have h : ∃ k, enc L k = enc L x := ⟨x,rfl⟩
  rw [←digests w x,Access.hash,reader,access]
  dsimp only
  rw [dite_eq_left h,(enc L).injective h.choose_spec]
  rfl

theorem read_feed (L : ℕ) (w : World) :
    (reader L w).coins (table L w) = Single.Xof.feed w := (Xof.feed L w).symm

def writable (L : ℕ) (xs : List Bytes) := ∀ x ∈ xs, ∃ i, enc L i = x

variable {ys zs : List Bytes}

theorem writable.merge : writable L (ys ++ zs) ↔ writable L ys ∧ writable L zs := by
  simp only [writable,List.mem_append,or_imp,forall_and]

theorem writable.agree (h : writable L ys) (w : World) :
    EqualOn (Single.Xof.hash w) ((reader L w).hash (table L w)) ys := by
  intro x hx
  obtain ⟨k,rfl⟩ := h x hx
  exact read_hash k

theorem writable.length (h : writable L ys) : ∀ x ∈ ys, fits L x := by
  intro x hx
  exact ((on_hash _).mp (h x hx)).1

theorem writable.list (h : writable L ys) : ∃ ks, List.map (enc L) ks = ys := by
  induction ys with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨k,rfl⟩ := h x List.mem_cons_self
    obtain ⟨ks,rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨k::ks,rfl⟩

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
