module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLanguages

@[expose] public section
/-! Charge ordinary draws to the circuit schedule and child operations to the child counter. The separate tally contains only hashes, checkpoints and typed zero-length identities. -/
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

namespace Accounting
open NativeBatch.Engine.Context (before)
variable {x dest : Cursor} {tok : Token} {goal : Circuit.Statement k → Prop}
    {task : Circuit.Replay.Spec (Vectors.index b) k goal}

def extra : Token → ℕ
  | .hash .. | .snapshot .. => 1
  | .field a _ _ => if a = HayateFlow.identity then 2 else 0
  | _ => 0

def tally (ts : List Token) := (ts.map extra).sum

def total (x : Cursor) := 2*x.draws + 2*x.children + x.parent.isSome.toNat

theorem step (ev : HayateRustTokens.Event w x tok y xs) :
    total x + xs.length ≤ total y + extra tok := by
  cases ev with
  | hash | snapshot | parent => simp [extra]
  | append => simp [total,extra,HayateFlow.message]
  | bytes => simp [total,extra,HayateFlow.drawn]
  | field =>
    simp only [total,extra,HayateFlow.drawn,List.length_cons,List.length_nil]
    split <;> omega
  | fork _ _ _ _ empty =>
    simp [total,extra,HayateFlow.split,empty]
  | finish _ _ active =>
    simp [total,extra,HayateFlow.join,active]
    omega

theorem total_trace (trace : HayateRustTokens.Trace w x ts dest xs) :
    total x + xs.length ≤ total dest + tally ts := by
  induction trace with
  | nil => simp [tally]
  | cons first _ ih =>
    have paid := step first
    simp only [tally,List.map_cons,List.sum_cons,List.length_append] at *
    omega

theorem schedule (task : Circuit.Replay.Spec (Vectors.index b) k goal) :
    before task ≤ 2^18 := by
  refine le_trans ?_ task.budget.1
  rw [Circuit.Replay.bill,List.length_append]
  exact Nat.le_add_right _ _

theorem count (trace : HayateRustTokens.Trace w x ts dest xs)
    (draws : dest.draws = x.draws + before task)
    (endp : dest.parent = none) (children : dest.children < 4) :
    xs.length ≤ 2*2^18 + 6 + tally ts := by
  have a := total_trace trace
  have b := schedule (b := b) task
  rw [total,total,endp,draws] at a
  simp only [Option.isSome_none,Bool.toNat_false] at a
  omega

theorem budget
    (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (sem : Interprets m fx out view w)
    (one : History m fx out u e.left.beforePCS ts xs)
    (two : History m fx out e.left.stop e.right.beforePCS us ys)
    (read : ok.RegisteredCalls claim pk header page doc doc' ts xs us ys)
    (left : Side.Bounds (ok.first.execution (b := true) (task := l) doc ts xs) L)
    (right : Side.Bounds (ok.second.execution (b := false) (task := r) doc' us ys) L)
    (cap : tally ts + tally us ≤ 2^38) :
    ok.Fits L doc doc' ts xs us ys := by
  have main := count (b := true) (task := l) (one.trace sem).1 read.rotation.draws
    ok.first.done ok.first.room
  have key := count (b := false) (task := r) (two.trace sem).1 read.switching.draws
    ok.second.done ok.second.room
  exact ⟨left,right,by omega⟩

end Accounting

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
