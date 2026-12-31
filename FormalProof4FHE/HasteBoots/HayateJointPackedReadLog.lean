module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadAccess

@[expose] public section
/-! Re-read the concrete verifier addresses into a receipt. Duplicates are preserved, and no digest is supplied by the prover. -/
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

def collect : List (Hash L) → Reads (Address L) Response (TraceLog L)
  | [] => .done []
  | i :: xs => .ask (.inr i) fun y =>
      (collect xs).bind fun rest => .done (⟨i,(Single.divide y).1⟩ :: rest)

theorem collect_ok (w : World) (ks : List (Hash L)) :
    (collect ks).result (table L w) = receipt w ks ∧
    (collect ks).cost (table L w) = ks.length := by
  induction ks with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [collect,Reads.result,Reads.cost,Reads.result_bind,Reads.cost_bind,ih.1,ih.2,
      add_zero,List.length_cons]
    have h : (Single.divide (table L w (.inr x))).1 = Single.Xof.hash w (enc L x) := digests w x
    rw [h]
    exact ⟨rfl,trivial⟩

def keys (L : ℕ) (xs : List Bytes) : List (Hash L) :=
  if h : writable L xs then h.list.choose else []

def capture (xs : List Bytes) : Program L (TraceLog L) := fun _ _ => collect (keys L xs)

theorem capture_ok {xs : List Bytes} (h : writable L xs) (w : World) :
    (keys L xs).map (enc L) = xs ∧ Program.Gives (L := L) (capture xs) w
      (receipt w (keys L xs)) xs.length := by
  have eq : (keys L xs).map (enc L) = xs := by rw [keys,dite_eq_left h];exact h.list.choose_spec
  have len := congrArg List.length eq
  rw [List.length_map] at len
  obtain ⟨read,price⟩ := collect_ok w (keys L xs)
  exact ⟨eq,Eventually.of_forall fun _ => ⟨read,(price.trans len).le⟩⟩

def addresses (L n : ℕ) (xs : List Bytes) : Fin n → Outer L :=
  if h : ∃ v : Fin n → Outer L, (List.ofFn v).map (outer L) = xs then h.choose
  else fun _ => Classical.choice (After.address L)

theorem addresses_eq (v : Fin n → Outer L) {xs : List Bytes}
    (eq : xs = (List.ofFn v).map (outer L)) : addresses L n xs = v := by
  have h : ∃ u : Fin n → Outer L, (List.ofFn u).map (outer L) = xs := ⟨v,eq.symm⟩
  rw [addresses,dite_eq_left h]
  have same := h.choose_spec.trans eq
  rw [List.map_ofFn,List.map_ofFn] at same
  exact funext fun i => (outer L).injective (congrFun (List.ofFn_injective same) i)

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
