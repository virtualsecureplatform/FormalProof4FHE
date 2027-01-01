module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixKnown

@[expose] public section
/-! Use the live opening path to justify prefix feedback on both sides of the handoff. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open Filter
open HayateWide (Reads)
open Wire (Bytes)
open ByteOracle (Address)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed (RawStream)
open ByteOracle.Xof.Deferred.Packed
open ByteOracle.Xof.Deferred.Packed.Adaptive
open Submission (full)
namespace Caller.Capped
open MachineCode.Queries (visited visited_bind visited_length)
variable {α T X Y : Type} {w : World} {n d L : ℕ} {x : X} {y : Y}
    {xs ys zs : List Bytes} {p : Program L X} {q : Program L (Option X)}
open ByteOracle (Outer)
open HayateCallList (effective)
open Audit (Flag Clear indices entries)
variable {i : Outer full} {ds other : List (Outer full)} {m k : ℕ}
    {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {log : CallLog α} {left right : ArgumentsAt α}
    {run : Program full (Option (CallLog α))}
open HayateRustTokens (Token)
open Caller.Messages (Recorded)
open Accounting (spent spent_append count_trace)
open Range (current idBytes)
open HayateFlow (Cursor)
variable {start stop : Cursor} {db : HayateConsistency.Log Bytes}
    {ts us vs pre post body : List Token}
open HayateRustCalls (Model Call Value)
open HayateRustRun (Effects)
open HayateRustAccepted (Surface)
open HayateDesign (Setup)
open NativeRootMessage (Digest)
open Range (entry entire)
open Caller.Messages (across)
variable {S : Type} {s : Surface} {a : Setup} {u z : S}
    {m₀ : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S}
    {cfg : Suite l r} {obj : Setup → Bool → Value α} {view : S → HayateFlow.Cursor}
    {rot : Opening l.r} {sw : Opening r.r} {app : Bytes} {profile : Digest}
theorem affordable_reads
    (ok : Both cfg obj a w view m₀ fx s c u z e rot sw)
    (completed : log = CallLog.capture view e xs ys)
    (main : Logged.Sent w (view u) ts (view e.left.beforePCS) xs)
    (key : Logged.Sent w (view e.left.stop) us (view e.right.beforePCS) ys)
    (cursor : Began (view u) app profile) (sz : rot.Sized a w)
    (clear : ¬early w log) :
    Known w 0 ts ∧ Known w (spent ts) us := by
  let seed := (NativeBatch.Path.forkKey rot.request.stages rot.request.parent).input
  let done := ok.first.process.choose.finishKey rot.result.state
  let log := entire w (xs ++ seed :: done :: ys)
  have origin : current idBytes log (view u) := by
    rw [cursor.start]
    exact ⟨rfl,[],CircuitFlow.Regular.start _ _ cursor.fit cursor.main⟩
  have seen : CircuitFlow.Logged idBytes log w xs :=
    fun _ mem _ => entry (List.mem_append_left _ mem)
  have later : CircuitFlow.Logged idBytes log w ys :=
    fun _ mem _ => entry (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
  have mid : current idBytes log (view e.left.stop) :=
    across ok.first sz main origin seen
      (entry (List.mem_append_right _ List.mem_cons_self))
      (entry (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  unfold early at clear
  have safe := not_not.mp clear
  rw [completed,CallLog.capture,listed_pair] at safe
  exact known_pair main key origin mid seen later safe
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
