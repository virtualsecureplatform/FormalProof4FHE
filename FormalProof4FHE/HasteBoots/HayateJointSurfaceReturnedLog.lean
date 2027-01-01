module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceReview

@[expose] public section
/-! An incorrect accepted result exposes the two openings in the final state. Only local observations of ordinary calls and PCS operands are needed. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Run Effects)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface submitted)
open HayateRustRoles (singleGate keySlot mainSlot)
open HayateRustVerifiers (packet setup comparisons gates)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Values (item elements)
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {v : Version} {k : ℕ} {i : Entry} {s : Surface} {b : Bool}
    {m : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S} {u z : S}
    {h : Session v k} {a : Setup} {w : World} {pk : HayateStatementWords.Key}
open Wire (Bytes)
open HayatePayload (Stream)
open HayateRustTokens (Token)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof.Deferred.Packed (Suite Pair)
open ByteOracle.Xof.Deferred.Packed.Adaptive
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k} {cfg : Suite l r}
    {L : ℕ} {D E : Type} {ctx : Contexts} {claim : Circuit.Statement k}
    {obj : Setup → Bool → Value α} {out : Emission α S} {view : S → HayateFlow.Cursor}
    {rot : Opening l.r} {sw : Opening r.r} {ts us : List Token} {xs ys : List Bytes}
    {header : Session cfg.version k} {doc : l.P} {doc' : r.P} {page : Stream}
variable {p : Drivers L α D E} {app : Bytes} {profile : Digest}
open HayateRustCausal (Language Causal)
open Observations (Action Answer Captured closing)
open HayateFlow (Cursor)
variable {q : Application α k} {vm : Machine α S} {y : Cursor} {log : Observations.Record α}
open Submission (full full_limit)
open Notice (RoleReader)
variable {n : ℕ} {f : Span α S} {o : Opening n}
    {goal : Circuit.Statement k → Prop} {task : Circuit.Replay.Spec (Vectors.index b) k goal}
variable {env : Interface α S} {vms : World → Machine α S}
open ByteOracle.Xof.Deferred.Packed (Report wrong falseAcceptance)
open Filter
variable {watch : S → CallLog α}

namespace CallLog

open HayateRustCausal (current Admits)

/-- These readers are witnesses for address coverage at a fixed world.
The byte program that produces the report is audit. It sees only the
query addresses and the two pre-call argument records. -/
theorem addresses_of_trace {args : ArgumentsAt α} {start stop : Cursor}
    (tr : HayateRustTokens.Trace w start ts stop xs) (sized : ∀ x ∈ xs, fits full x) :
    ∃ reader : Reader full α (Observations.Record α), reader.Arrives w xs args := by
  obtain ⟨past,cap⟩ := Observations.exists_log (α := α) tr
  let data := past ++ closing args
  let next := fun prior : Observations.Record α => current (data.drop prior.length)
  have path : Admits next data := by
    intro pre suffix eq
    exact congrArg current ((congrArg (List.drop pre.length) eq).trans List.drop_left)
  exact ⟨_,Observations.arrives cap.read sized path⟩

theorem addresses {args : ArgumentsAt α} (ops : History m fx out u z ts xs)
    (sem : Interprets m fx out view w) (room : Slices m fx out) :
    ∃ reader : Reader full α (Observations.Record α), reader.Arrives w xs args :=
  addresses_of_trace (ops.trace sem).1 (ops.slices room)

theorem Tracked.exposes
    (track : Tracked watch env.view (vms w).model (vms w).effects (env.emit w))
    (base : watch (vms w).start = empty)
    (ok : Both cfg obj a w env.view (vms w).model (vms w).effects s c (vms w).start z e rot sw)
    (calls : env.Local obj a w (vms w))
    (one : History (vms w).model (vms w).effects (env.emit w) (vms w).start e.left.beforePCS ts xs)
    (two : History (vms w).model (vms w).effects (env.emit w) e.left.stop e.right.beforePCS us ys)
    (init : Initial cfg pk env.ctx a w (vms w).model s c)
    (cursor : Began (env.view (vms w).start) app profile)
    (read : ok.RegisteredCalls claim pk header page doc doc' ts xs us ys)
    (tally : Accounting.tally ts + Accounting.tally us ≤ 2^38)
    (bad : wrong claim) :
    (watch z).Exposes cfg obj env.ctx a pk w := by
  obtain ⟨front,main⟩ := addresses (args := argumentsAt e.left.pcs (env.view e.left.beforePCS))
    one calls.events calls.sizes
  obtain ⟨back,key⟩ := addresses (args := argumentsAt e.right.pcs (env.view e.right.beforePCS))
    two calls.events calls.sizes
  let p : Game.ReaderPair α := ⟨env.ctx,fun _ => front,fun _ _ => back⟩
  have starts : ok.Started p pk doc ts xs ys := ⟨main,key⟩
  obtain ⟨left,right⟩ := ok.sized init calls.columns calls.adaptation calls.verifier claim
  have room := Accounting.budget ok calls.events one two read
    (left.bounds (b := true) (task := l) (d := doc) ok.first)
    (right.bounds (b := false) (task := r) (d := doc') ok.second) tally
  have checked := ok.checked calls.methods init cursor full_limit one two starts room read
  have idx : Indexed (watch z) obj (ok.pair header app profile doc doc' ts xs us ys)
      rot.bytes sw.bytes :=
    by
      refine ⟨argumentsAt e.left.pcs (env.view e.left.beforePCS),
        argumentsAt e.right.pcs (env.view e.right.beforePCS),?_,?_,?_⟩
      · exact track.complete ok.run base one two
      · exact ok.first.decoded
      exact ok.second.decoded
  refine idx.exposes (p := p) (pk := pk) checked (ok.ran init read.key starts room) bad ?_
  have mainCost := Accounting.count (b := true) (task := l) (one.trace calls.events).1
    read.rotation.draws ok.first.done ok.first.room
  have keyCost := Accounting.count (b := false) (task := r) (two.trace calls.events).1
    read.switching.draws ok.second.done ok.second.room
  have estimate := Submission.estimate checked
  change _ ≤ 3*(xs.length + ys.length) + 19304748 at estimate
  exact (Nat.add_le_add_left estimate (7+2^31)).trans (by omega)

end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
