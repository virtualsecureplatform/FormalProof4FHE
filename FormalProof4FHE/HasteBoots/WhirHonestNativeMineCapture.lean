module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeTaped

@[expose] public section
/-! Extract both opening assignments directly from the prelude oracle program. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMineCapture
open InputIndexedOracle NativeTranscript
open WhirHonestNativeTaped (Recorded assigned)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeVeilPackets (Programmed)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestCompleteIssue (Static job)
open WhirHonestQueryInputs (fixed plans sources space)
open WhirHonestStreamDesign (Request)
open WhirHonestAdaptivePlan (value)
open WhirHonestNativeCoverage (replay)
noncomputable section

private theorem convert (u : WhirFixedAssignment.Fixed) (j : WhirHonestQuerySchedule.Job u)
    (world : World) :
    WhirPreludeCases.tape (OracleProgram.run (WhirHonestQuerySchedule.stage u j)
      (WhirSharedMachine.shared world)).run.2 =
    WhirHonestReaderTape.recorded (WhirHonestQuerySchedule.fixed u j)
      (WhirHonestQuerySchedule.plan u j) world := rfl

variable (r : Request) (ok : r.table.ready = true) (w : World)
local notation "I" => base r ok
local notation "F" => fixed I
local notation "J" => WhirHonestCompleteCollect.chosen r ok w
local notation "P" => value (replay r ok) w

private theorem result {A : Type} {u : WhirFixedAssignment.Fixed} {world : World}
    {p : OracleProgram.Program (WhirHonestQuerySchedule.Job u × World)}
    {f : OracleProgram.Program A} {j : WhirHonestQuerySchedule.Job u} {n : ℕ}
    (h : WhirHonestQuerySchedule.Report world p j f (WhirHonestQuerySchedule.stage u j) n) :
    value p world = (j,WhirHonestReaderTape.recorded (WhirHonestQuerySchedule.fixed u j)
      (WhirHonestQuerySchedule.plan u j) world) :=
  h.1.trans (congrArg (Prod.mk j) (convert u j world))

set_option maxHeartbeats 900000 in
theorem recorded (pre : Static r ok) :
    P = (J,WhirHonestReaderTape.recorded (WhirHonestQuerySchedule.fixed F J)
      (WhirHonestQuerySchedule.plan F J) w) := by
  have h := result (WhirHonestQuerySampling.report F (plans I) (space I) r.advice.aux
    r.layout r.fields w pre.first)
  unfold WhirHonestCompleteCollect.chosen WhirHonestNativeCoverage.replay
  exact h

theorem both (v : Blinding (fixed (base r ok)).base.rl) (u : Blinding (fixed (base r ok)).base.rr)
    (pre : Static r ok) (hit : sampled r ok w) (set : ∀ k, Programmed (plans I k) v u) :
    Recorded F (P).1 (P).2 v u := by
  have built := WhirHonestCompleteInstalled.valid r.advice.aux r.layout F w (plans I) J
    pre.attempts pre.route (sources I) pre.stable pre.result pre.first pre.sep r.fields hit
  have prog : Programmed (J).seed v u := by rw [hit.seed]; exact set _
  have ready := hit.ready
  have h := assigned F J r.advice.aux r.layout w v u ready prog built
  exact (congrArg (fun p : WhirHonestQuerySchedule.Job F × World =>
    Recorded F p.1 p.2 v u) (recorded r ok w pre)).mpr h
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMineCapture
