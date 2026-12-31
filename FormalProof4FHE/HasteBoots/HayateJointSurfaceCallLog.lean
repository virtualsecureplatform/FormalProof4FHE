module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceQueryReplay

@[expose] public section
/-! Derive the two opening arguments, ordinary addresses and their cost from per-method log updates on the actual returned state. -/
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

/-- The log contains the exact pre-call arguments and the ordinary
queries since the previous opening. It records no hash responses. -/
structure CallLog (α : Type) where
  openings : List (ArgumentsAt α × List Bytes)
  pending : List Bytes

namespace CallLog

def empty : CallLog α := ⟨[],[]⟩

def issue (log : CallLog α) (xs : List Bytes) : CallLog α :=
  ⟨log.openings,log.pending ++ xs⟩

def enter (log : CallLog α) (args : ArgumentsAt α) : CallLog α :=
  ⟨log.openings ++ [(args,log.pending)],[]⟩

/-- A conservative allowance for each installed PCS implementation.
The outer program will also reconstruct its own opening and digest receipt. -/
def charge (log : CallLog α) :=
  (log.openings.map fun p => p.2.length).sum + log.pending.length + 2^30*log.openings.length

theorem issue_charge (log : CallLog α) (xs : List Bytes) :
    (log.issue xs).charge = log.charge + xs.length := by
  simp only [charge,issue,List.length_append]
  omega

theorem enter_charge (log : CallLog α) (args : ArgumentsAt α) :
    (log.enter args).charge = log.charge + 2^30 := by
  simp only [charge,enter,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,List.length_append,List.length_cons,List.length_nil]
  omega

def pair (first second : ArgumentsAt α) (xs ys : List Bytes) : CallLog α :=
  ⟨[(first,xs),(second,ys)],[]⟩

theorem pair_charge (first second : ArgumentsAt α) (xs ys : List Bytes) :
    (pair first second xs ys).charge = xs.length + ys.length + 2^31 := by
  simp only [pair,charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil]
  omega

def capture (view : S → Cursor) (e : Trace α S) (xs ys : List Bytes) :=
  pair (argumentsAt e.left.pcs (view e.left.beforePCS))
    (argumentsAt e.right.pcs (view e.right.beforePCS)) xs ys

/-- These are rules for individual primitive calls. There is no
assumption about the order in which the caller issues them. -/
structure Tracked (watch : S → CallLog α) (view : S → Cursor)
    (m : Model α) (fx : Effects α S) (out : Emission α S) : Prop where
  ordinary : ∀ name c u z ts xs, name ≠ verifyProjected → m.primitive name c →
    fx.leaf name c u z → out name c u z ts xs → watch z = (watch u).issue xs
  opening : ∀ c u z, m.primitive verifyProjected c → fx.leaf verifyProjected c u z →
    watch z = (watch u).enter (argumentsAt c (view u))
  returned : ∀ c u z, fx.leaf "mir::return" c u z → watch z = watch u

namespace Tracked
variable {watch : S → CallLog α} (track : Tracked watch view m fx out)
include track

theorem history (h : History m fx out u z ts xs) :
    watch z = (watch u).issue xs := by
  induction h with
  | nil => simp [issue]
  | cons ordinary result call send _ ih =>
    rw [ih,track.ordinary _ _ _ _ _ _ ordinary result call send]
    simp only [issue,List.append_assoc]

theorem complete (run : e.Accepted m fx s c u z) (init : watch u = empty)
    (one : History m fx out u e.left.beforePCS ts xs)
    (two : History m fx out e.left.stop e.right.beforePCS us ys) :
    watch z = capture view e xs ys := by
  have left := run.rotation.verify
  have right := run.switching.verify
  rw [track.returned _ _ _ run.retired,track.returned _ _ _ run.switched,
    track.opening _ _ _ right.returns.primitive_call (leaf right),track.history two,
    track.opening _ _ _ left.returns.primitive_call (leaf left),track.history one,init]
  rfl

end Tracked
end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
