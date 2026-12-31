module
public import FormalProof4FHE.HasteBoots.HayateJointCircuitSide

@[expose] public section
/-! Chain the two native calls across intervening circuit
events. Both accepted payloads are arbitrary byte strings. Continuation
uses the parent returned by the source machine. -/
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

def resume {r : ℕ} (req : Request r) (y : HayateFlow.Cursor) (parent : Transcript) :
    HayateFlow.Cursor :=
  ⟨parent,none,y.children+1,y.draws+dim req.plan+3⟩

def transition (main : Bool) {task : Spec (Vectors.index main) k goal}
    (rc : ReaderConfig task a L) (draw : Fin task.schedule.length → Outer L)
    (w : World) (names : Names) (keys : List (Hash L)) (claim : Circuit.Statement k)
    (page : Stream) (bs : Bytes) (x next : HayateFlow.Cursor) :=
  ∃ (req : Request task.r) (y : HayateFlow.Cursor) (body : task.P) (pf : Vectors.Proof)
    (e : Cursor) (parent child : Transcript),
    frontRun main draw w keys x y ∧ y.current = req.parent ∧
    Vectors.parse bs = some pf ∧ (load req w a pf).accepts e parent child ∧
    next = resume req y parent ∧ names = e.names ∧ hits L keys e.queries ∧
    CircuitSide main rc draw w keys claim page req body pf ∧
    ∃ b : (load req w a pf).Process, suffixNames draw b ∧ reported L keys (b.finishKey e.state)

theorem resumed {b : (load req w a pf).Process}
    (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (prior : Earlier main rc draw w keys y es) (same : y.current = req.parent)
    (log : CircuitLog main rc draw w keys claim page req body pf es y.children)
    (verified : (load req w a pf).verifies b e) (endp : b.closed e.state = (parent,child))
    (finish : reported L keys (b.finishKey e.state)) :
    Ready L (enc L) (receipt w keys) (resume req y parent)
      (rc.offset + task.schedule.length) (slot main + 1) := by
  let c := load req w a pf
  have regular := prior.regular
  rw [same] at regular
  have ok := log.fits limit verified
  have after := regular.sealed log.room b ok e.state (log.fork.stored w) (finish.stored w)
  have values := b.parent_next ok log.slot.1 e.state
  erw [endp] at after values
  refine ⟨rfl,?_,b.completed es e.state,after,?_⟩
  · change (HayateRustFrames.values parentLabel parent).length = _
    rw [values.2,List.length_append]
    change (HayateRustFrames.values parentLabel req.parent).length + 1 = _
    rw [log.slot.2,log.mode]
    rfl
  obtain ⟨d,_⟩ := verified.1.1.2
  have vv := c.validated verified.1 log.limit
  have order := log.recorded b
  have eq := CircuitFlow.offset_add (result := e.state) (path := b)
    ok (c.bounded_seed b vv d) order.1 order.2
  rwa [List.length_ofFn] at eq

omit [Fintype R] [DecidableEq R] in
theorem transition.record (h : transition main rc (ns z) w names keys claim page bs x next)
    (limit : 2^27+L < TranscriptFrame.lengthLimit)
    (init : Ready L (enc L) (receipt w keys) x rc.offset (slot main)) :
    run main (scanner rc) ns w z dense names keys claim page bs ∧
    Ready L (enc L) (receipt w keys) next (rc.offset + task.schedule.length) (slot main + 1) := by
  obtain ⟨req,y,body,pf,e,parent,child,front,same,read,ok,rfl,rfl,queries,info,b,order,finish⟩ := h
  obtain ⟨es,earlier⟩ := front.before_call init
  have log := info.register earlier front.2.1 same order
  obtain ⟨actual,verified,output⟩ := (Context.deferred_iff ..).mp ok
  cases Context.unique b actual
  refine ⟨?_,resumed limit earlier same log verified output finish⟩
  have call : acceptedCall main rc (ns z) w e.names keys claim page
      req body es y.children bs e parent child := by
    refine ⟨⟨pf,read,ok⟩,rfl,queries,?_⟩
    intro pf' other
    cases Option.some.inj (read.symm.trans other)
    exact log
  exact call.run limit

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
