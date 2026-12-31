module
public import FormalProof4FHE.HasteBoots.HayateJointFrontRun

@[expose] public section
/-! Public circuit conditions for a role. The verifier log
records the actual SHAKE names. Replay obtains positioning, framing
and child history from the circuit and opening executions. -/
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

open CircuitFlow (Ready Regular Aligned)
open Context (before)
open HayateRustTokens (Trace Token)
open HayateRustFrames (values misses)
open HayateHistory (Page)
variable {draw : Fin task.schedule.length → Outer L} {x y next : HayateFlow.Cursor}
    {e : Cursor} {parent child : Transcript}

def messages (main : Bool) {task : Spec (Vectors.index main) k goal}
    (rc : ReaderConfig task a L) (draw : Fin task.schedule.length → Outer L)
    (w : World) (keys : List (Hash L)) (req : Request task.r)
    (body : task.P) (pf : Vectors.Proof) :=
  ∀ j : Fin task.schedule.length, j.val < before task →
    ∀ p : Page, Journal.Written (enc L) (receipt w keys) (outer L (draw j)) p →
      (p.keys.filterMap (Screen.index (outer L))).drop rc.offset =
        (List.ofFn draw).take (j.val+1) →
      let past := ((List.ofFn draw).map (response L w)).take j.val
      ∃ data, rc.pre j p past = some data ∧
        Joint.Early.Display data.header (Vectors.tables (load req w a pf).original pf) ∧
        data.showData = Context.circuit task a body past

theorem messages.read (h : messages main rc draw w keys req body pf)
    (prior : Earlier main rc draw w keys y es) :
    (load req w a pf).prefixRead rc body draw (response L w) (enc L) (receipt w keys) := by
  intro j lt
  obtain ⟨p,written,order⟩ := prior.lookup j lt
  obtain ⟨data,view⟩ := h j lt p written order
  exact ⟨p,data,written,order,view⟩

structure CircuitSide (main : Bool) {task : Spec (Vectors.index main) k goal}
    (rc : ReaderConfig task a L) (draw : Fin task.schedule.length → Outer L)
    (w : World) (keys : List (Hash L)) (claim : Circuit.Statement k) (page : Stream)
    (req : Request task.r) (body : task.P) (pf : Vectors.Proof) : Prop where
  mode : req.plan.layout.lift = main
  shape : rc.shape = Manifest.config req.plan
  context : req.stages.ctx = req.plan.layout.ctx
  layouts : req.plan.layout.lift = true → req.stages.explicit = true
  limit : (load req w a pf).stages.total ≤ 320*1024+96
  fork : reported L keys (Path.forkKey req.stages req.parent).input
  visible : ∀ {y es}, Earlier main rc draw w keys y es →
    (load req w a pf).prefixRead rc body draw (response L w) (enc L) (receipt w keys)
  check : ∀ (d : (load req w a pf).Dimensions) (v : NativeBatch.Valid req.stages pf),
    let c := load req w a pf
    let u := Vectors.tables c.original pf
    let lab := PublicRows.assign req.plan.size (task.pub claim)
    hits L keys (Directory.queries u d.valid req.fit (Single.Xof.hash w)) ∧
    PublicRows.trusted a (Vectors.index main) u d.valid (Single.Xof.hash w)
      (enc L) (receipt w keys) lab ∧
    c.publicChecks v d body (List.ofFn (response L w ∘ draw)) claim page

def suffixNames {task : Spec (Vectors.index main) k goal} (draw : Fin task.schedule.length → Outer L)
    {r : ℕ} {plan : HayateReadRows.Plan r} {c : Context plan} (b : c.Process) :=
  b.requests.map Prod.fst = ((List.ofFn draw).drop (before task)).map (outer L)

theorem CircuitSide.register (side : CircuitSide main rc draw w keys claim page req body pf)
    (prior : Earlier main rc draw w keys y es) (room : y.children < 4)
    (same : y.current = req.parent)
    {b : (load req w a pf).Process} (suffix : suffixNames draw b) :
    CircuitLog main rc draw w keys claim page req body pf es y.children := by
  have ready := prior.regular.hist
  have slot := prior.uses
  rw [same] at ready slot
  refine ⟨side.mode,side.shape,side.context,side.layouts,side.limit,
    ⟨ready.dec,by rw [side.mode];exact slot⟩,ready,room,side.fork,⟨b,prior.order suffix⟩,
    side.visible prior,side.check⟩

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
