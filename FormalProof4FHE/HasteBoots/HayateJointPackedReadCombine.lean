module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadCoverage

@[expose] public section
/-! Combine the native transcript and the byte-level projected verifier. The returned record supplies the parent cursor, complete hash input list and both kinds of challenges. -/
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

namespace Side
variable (e : Execution task a w)
    {pk : HayateStatementWords.Key}
    {v : Version} {rdr : RoleReader v main task} {small : k ≤ 1024} {h : Session v k}
    {start : HayateFlow.Cursor} {addr : Fin task.schedule.length → Outer L}

variable {r : ℕ}
structure Start (r : ℕ) where
  request : Request r
  stop : HayateFlow.Cursor
  proof : Bytes

structure Result where
  finish : HayateFlow.Cursor
  names : Names
  challenges : List Bytes
  inputs : List Bytes

def output : Result := ⟨e.finish,e.result.names,e.challenges,e.inputs⟩

def draft (q : Request r) (z : Pending) : Vectors.Pending q.plan.count q.width :=
  ⟨q.stages.ctx,q.plan.layout.commit,q.plan.layout.rows,q.plan.size.trans q.size,
    z.answers,HayateHistory.frames z.next.input⟩

def finish (a : Setup) (b : Start r) (calls : List Bytes)
    (pf : Vectors.Proof) (z : Pending) : Program L (Option Result) :=
  let q := b.request
  (verify L a q.plan.layout.lift q.plan.layout.cap q.fit (draft q z) b.proof).bind fun run =>
    match run.2 with
    | .done s =>
      (close z pf s.state).map fun done =>
        let ks := calls.filter (fun x => decide (¬ HayateDomains.challenge x))
        let fork := (Path.forkKey q.stages q.parent).input
        some ⟨resume q b.stop done.1,s.names,HayateCallList.effective calls ++ z.calls.map Prod.fst,
          ks ++ [fork] ++ run.1 ++ s.queries ++ [done.2]⟩
    | _ => Program.done none

def read (a : Setup) (b : Start r) (calls : List Bytes) : Program L (Option Result) :=
  match Vectors.parse b.proof with
  | none => Program.done none
  | some pf => thenSome (initial b.request.stages pf b.request.parent) (finish a b calls pf)

def beginAt (bs : Bytes) : Start task.r := ⟨e.request,e.stop,bs⟩

theorem verify_eq (ok : Within e L) (pass : e.accepts bs) (d : e.ctx.Dimensions) :
    (verify L a e.request.plan.layout.lift e.request.plan.layout.cap e.request.fit
      (draft e.request (pending e.path)) bs).Gives w
        (e.directory d,.done e.result) ((e.directory d).length + e.result.total) := by
  exact verify_ok (e.ctx.adapt d e.path.beforeSeed e.path.supplied)
    pass.1 (e.passed pass).2.2 (ok.dirs d) ok.auth

end Side

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
