module
public import FormalProof4FHE.HasteBoots.HayateJointEngineFront

@[expose] public section
/-! Derive the full scanner observation from the earlier
circuit reader and one recorded fork. No assumed decoding for the
BatchFold calls or their challenge prefixes remains. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open Circuit Circuit.Replay
open HayateRepresentable (mapped serial)
open HayatePayload (Stream)
namespace Context
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {plan : HayateReadRows.Plan task.r} (c : Context plan) (b : c.Process)
    (v : Valid c.u c.pf) (d : c.Dimensions) (body : task.P)
    (raw : List HayateProfiles.Tape) (claim : Circuit.Statement k) (page : Stream)

open HayateHistory (Page)
open HayateProfiles (Tape)
open Joint.Early (Header Preview Display)
open ByteOracle (Outer outer)
open Manifest (config)
variable {L : ℕ} {a : Setup}

variable {off : ℕ} {es : List HayateHistory.Event} {V X : Type}
    {enc : X ↪ Bytes} {log : HayateConsistency.Log X} {size : ℕ}
    (rc : ReaderConfig task a L)
    {ns : V → Fin task.schedule.length → Outer L} {z : V}
    {f : Outer L → HayateProfiles.Tape}

theorem scanned (ok : Fits c.u c.pf)
    (ready : Path.parentReady plan c.parent)
    (explicit : plan.layout.lift = true → c.u.explicit = true)
    (ctx : c.u.ctx = plan.layout.ctx) (shape : rc.shape = config plan)
    (depth : dim plan = (stage i).K.log2)
    (h : History enc log c.parent es size) (bound : size ≤ 4)
    (hit : Journal.held enc log (Path.forkKey c.u c.parent).input
      (InputIndexedOracle.block c.W (Path.forkKey c.u c.parent).input 0 64))
    (reported : c.reports b (ns z) rc.offset es)
    (earlierRead : c.prefixRead rc body (ns z) f enc log) :
    (scanner rc).observed ns f z enc log (Vectors.tables c.original c.pf)
      (c.paper b v d body) := by
  intro j
  by_cases lt : j.val < before task
  · obtain ⟨page,y,base,order,pre,headers,panel⟩ := earlierRead j lt
    refine ⟨page,y,base,order,?_,headers,?_⟩
    · rw [scanner]
      dsimp only
      rwa [ite_eq_left lt]
    rw [c.earlier b v d body _ a (by rw [prefixLength];exact lt)]
    exact panel
  obtain ⟨k,rfl⟩ := in_suffix j depth lt
  obtain ⟨y,parsed,displayed,shown⟩ := c.parsed_last (a := a) b v d body
    _ ok ready explicit ctx depth es k (prefixLength (ns z) f _)
  refine ⟨b.page es k,y,?_,c.ordered b v (ns z) ok depth reported k,?_,displayed,shown⟩
  · change Journal.Written enc log (outer L (ns z (position task depth k))) _
    rw [c.alignment b v (ns z) depth reported k]
    exact b.written v ok h bound hit k
  rw [scanner]
  dsimp only
  rwa [ite_eq_right lt,shape]

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
