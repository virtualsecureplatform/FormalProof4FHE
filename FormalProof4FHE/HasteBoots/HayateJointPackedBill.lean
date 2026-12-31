module
public import FormalProof4FHE.HasteBoots.HayateJointPackedPair

@[expose] public section
/-! Derive the reader coverage and receipt cap from the two executions. -/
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

include log in
theorem Recorded.hits_all : hits L r.keys (e.inputs pk) := by
  intro x hx
  rw [←log.entries] at hx
  exact List.mem_map.mp hx

include log in
theorem Recorded.roles : hits L r.keys e.left.inputs ∧ hits L r.keys e.right.inputs :=
  ⟨fun x hx => log.hits_all x (List.mem_append_left _ (List.mem_append_right _ hx)),
    fun x hx => log.hits_all x (List.mem_append_right _ hx)⟩

include pass log in
theorem Checked.authentic : e.header.Authentic a w r.keys pk claim :=
  ⟨pass.statement,pass.repeated,pass.bank,fun x hx =>
    log.hits_all x (List.mem_append_left _ (List.mem_append_left _ hx))⟩

include pass in
theorem Checked.cost :
    (e.inputs pk).length ≤ e.left.sideCalls.length + e.right.sideCalls.length + 9652309 ∧
    e.left.result.draws.length = 23 ∧ e.right.result.draws.length = 9 := by
  have left := e.left.price
    (RoleReader.shape cfg.small pass.rotation.shape pass.rotation.cap).1 pass.rotation.opening
  have right := e.right.price
    (RoleReader.shape cfg.small pass.switching.shape pass.switching.cap).1 pass.switching.opening
  refine ⟨?_,left.2,right.2⟩
  rw [inputs,List.length_append,List.length_append,prepare,PublicRows.count_both]
  have l := left.1
  have u := right.1
  change _ ≤ e.left.sideCalls.length + 4524251 at l
  change _ ≤ e.right.sideCalls.length + 3014493 at u
  omega

include pass log in
theorem Checked.cap (budget : e.bounded) : r.keys.length ≤ 2^40 := by
  have len := congrArg List.length log.entries
  rw [List.length_map] at len
  exact len.trans_le (pass.cost.1.trans budget)

theorem of_tokens (tokens : (e.left.tokens.length + e.right.tokens.length)*2 + 9652309 ≤ 2^40)
    (ok : e.Checked pk r claim xs bs bs') : e.bounded := by
  have l := Execution.side_bound ok.rotation.circuit
  have u := Execution.side_bound ok.switching.circuit
  have bl : e.left.sideCalls.length ≤ e.left.calls.length := List.length_filter_le _ _
  have bu : e.right.sideCalls.length ≤ e.right.calls.length := List.length_filter_le _ _
  unfold bounded
  omega

end Pair

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
