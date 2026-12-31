module
public import FormalProof4FHE.HasteBoots.HayateJointCircuitLog

@[expose] public section
/-! An accepted byte call with a circuit prefix supplies
the registration needed by the PQ128 experiment. Derive all suffix
checks from the unique process returned by the machine. -/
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

omit [Fintype R] [DecidableEq R] in
theorem CircuitLog.registration
    (h : CircuitLog main rc (ns z) w keys claim page req body pf es size)
    (limit : 2^27+L < TranscriptFrame.lengthLimit)
    {b : (load req w a pf).Process} {e : Cursor} (pass : (load req w a pf).verifies b e) :
    obligations main (scanner rc) ns w z dense keys claim page req body pf := by
  let c := load req w a pf
  have ok := h.fits limit pass
  have valid := c.validated pass.1 h.limit
  have depth := Context.depth_of_mode h.mode
  refine ⟨h.mode,ok,Context.registered_defaults valid h.layouts dense,h.limit,?_⟩
  intro path
  have order := h.recorded path
  refine ⟨⟨depth,c.alignment path valid (ns z) depth order⟩,?_⟩
  intro d v
  obtain ⟨calls,trusted,checks⟩ := h.publicPart d v
  exact ⟨calls,trusted,checks,c.scanned path v d body rc ok h.slot h.layouts h.context h.shape
    depth h.prior h.room.le (h.fork.stored w) order h.front⟩

def acceptedCall (main : Bool) {task : Spec (Vectors.index main) k goal}
    (rc : ReaderConfig task a L) (draw : Fin task.schedule.length → Outer L)
    (w : World) (names : Names) (keys : List (Hash L)) (claim : Circuit.Statement k) (page : Stream)
    (req : Request task.r) (body : task.P) (es : List HayateHistory.Event) (size : ℕ)
    (bs : Bytes) (e : Cursor) (parent child : Transcript) :=
  invoked req w a bs e parent child ∧ names = e.names ∧ hits L keys e.queries ∧
    ∀ pf, Vectors.parse bs = some pf →
      CircuitLog main rc draw w keys claim page req body pf es size

variable {parent child : Transcript} {e : Cursor}

omit [Fintype R] [DecidableEq R] in
theorem acceptedCall.run
    (h : acceptedCall main rc (ns z) w names keys claim page req body es size bs e parent child)
    (limit : 2^27+L < TranscriptFrame.lengthLimit) :
    run main (scanner rc) ns w z dense names keys claim page bs := by
  refine ⟨req,e,parent,child,body,h.1,h.2.1,h.2.2.1,?_⟩
  intro pf read
  obtain ⟨pf',read',b,pass,_⟩ := (decoded ..).mp h.1
  cases Option.some.inj (read.symm.trans ((Vectors.parse_iff ..).mpr read'))
  exact (h.2.2.2 pf read).registration limit pass

theorem acceptedCall.exit {draw : Fin task.schedule.length → Outer L}
    (h : acceptedCall main rc draw w names keys claim page req body es size bs e parent child)
    (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (finish : ∀ pf, Vectors.parse bs = some pf → ∀ b : (load req w a pf).Process,
      reported L keys (b.finishKey e.state)) :
    ∃ next : List HayateHistory.Event, History (enc L) (receipt w keys) parent next (size+1) ∧
      (drawLog L next).drop rc.offset = List.ofFn draw ∧ size+1 ≤ 4 ∧
      (HayateRustFrames.values parentLabel parent).length = (if main then 0 else 1) + 1 := by
  obtain ⟨pf,read,b,pass,eq⟩ := (decoded ..).mp h.1
  have parsed := (Vectors.parse_iff ..).mpr read
  have logs := h.2.2.2 pf parsed
  have ok := logs.fits limit pass
  have step := b.continued ok logs.prior e.state ((finish pf parsed b).stored w)
  have vals := b.parent_next ok logs.slot.1 e.state
  let c := load req w a pf
  have order := logs.recorded b
  obtain ⟨d,_⟩ := pass.1.1.2
  rw [eq] at step vals
  refine ⟨_,step,(c.report_at b (c.validated pass.1 logs.limit) d draw ok order.1).mp order,
    logs.room,?_⟩
  rw [vals.2,List.length_append]
  change (HayateRustFrames.values parentLabel req.parent).length + 1 = _
  rw [logs.slot.2,logs.mode]

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
