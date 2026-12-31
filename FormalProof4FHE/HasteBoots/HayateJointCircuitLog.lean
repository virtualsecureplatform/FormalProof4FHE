module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredPQ
public import FormalProof4FHE.HasteBoots.HayateJointEngineUnique
public import FormalProof4FHE.HasteBoots.HayateJointNativeFit

@[expose] public section
/-! Registration outside the projected opening. The circuit
provides its prefix trace, public rows and role checks. A single
address list covers the executed suffix. -/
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

open Context (ReaderConfig scanner)
open NativeBatch
open NativeTranscript (Transcript)
open HayateHistory (Event)
variable {rc : ReaderConfig task a L}
    {ns : Output L R → Fin task.schedule.length → Outer L}
    {w : World} {z : Output L R} {names : Names} {keys : List (Hash L)}
    {claim : Circuit.Statement k} {page : Stream} {bs : Bytes}
    {req : Request task.r} {body : task.P} {pf : Vectors.Proof}
    {es : List HayateHistory.Event} {size : ℕ}

def reported (L : ℕ) (keys : List (Hash L)) (x : Bytes) := ∃ k ∈ keys, enc L k = x

theorem reported.stored {x : Bytes} (h : reported L keys x) (w : World) :
    Journal.held (enc L) (receipt w keys) x (Single.Xof.hash w x) := by
  obtain ⟨k,h,rfl⟩ := h
  exact ⟨k,rfl,List.mem_map.mpr ⟨k,h,rfl⟩⟩

structure CircuitLog (main : Bool) {task : Spec (Vectors.index main) k goal}
    (rc : ReaderConfig task a L) (draw : Fin task.schedule.length → Outer L)
    (w : World) (keys : List (Hash L)) (claim : Circuit.Statement k) (page : Stream)
    (req : Request task.r) (body : task.P) (pf : Vectors.Proof)
    (es : List HayateHistory.Event) (size : ℕ) : Prop where
  mode : req.plan.layout.lift = main
  shape : rc.shape = Manifest.config req.plan
  context : req.stages.ctx = req.plan.layout.ctx
  layouts : req.plan.layout.lift = true → req.stages.explicit = true
  limit : (load req w a pf).stages.total ≤ 320*1024+96
  slot : Path.parentReady req.plan req.parent
  prior : History (enc L) (receipt w keys) req.parent es size
  room : size < 4
  fork : reported L keys (Path.forkKey req.stages req.parent).input
  order : ∃ b : (load req w a pf).Process, (load req w a pf).reports b draw rc.offset es
  front : (load req w a pf).prefixRead rc body draw (response L w) (enc L) (receipt w keys)
  publicPart : ∀ (d : (load req w a pf).Dimensions)
      (v : NativeBatch.Valid req.stages pf),
      let c := load req w a pf
      let u := Vectors.tables c.original pf
      let lab := PublicRows.assign req.plan.size (task.pub claim)
      hits L keys (Directory.queries u d.valid req.fit (Single.Xof.hash w)) ∧
      PublicRows.trusted a (Vectors.index main) u d.valid (Single.Xof.hash w)
        (enc L) (receipt w keys) lab ∧
      c.publicChecks v d body (List.ofFn (response L w ∘ draw)) claim page

theorem CircuitLog.recorded {draw : Fin task.schedule.length → Outer L}
    (h : CircuitLog main rc draw w keys claim page req body pf es size)
    (b : (load req w a pf).Process) :
    (load req w a pf).reports b draw rc.offset es := by
  obtain ⟨x,hx⟩ := h.order
  cases Context.unique x b
  exact hx

theorem CircuitLog.fits {draw : Fin task.schedule.length → Outer L}
    (h : CircuitLog main rc draw w keys claim page req body pf es size)
    (limit : 2^27 + L < TranscriptFrame.lengthLimit)
    {e : Cursor} {b : (load req w a pf).Process} (run : (load req w a pf).verifies b e) :
    NativeBatch.Fits req.stages pf := by
  let c := load req w a pf
  have v := c.validated run.1 h.limit
  have depth := Context.depth_of_mode h.mode
  have placed := c.alignment b v draw depth (h.recorded b)
  obtain ⟨key,_,eq⟩ := h.fork
  exact b.fits_logged limit ⟨key,eq⟩ ⟨_,placed ⟨0,by omega⟩⟩

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
