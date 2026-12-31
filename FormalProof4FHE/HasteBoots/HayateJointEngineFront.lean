module
public import FormalProof4FHE.HasteBoots.HayateJointEngineDecoder

@[expose] public section
/-! Isolate the circuit part of the page reader. Its data
depend only on earlier tapes, the role and the claimed word. -/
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

def circuit (task : Spec i k goal) (a : Setup) (body : task.P)
    (l : List HayateProfiles.Tape) (y : Word i task.r) : (task.frames a).Data :=
  let u := (pool a i y,body)
  let v := task.role body
  if l.length < task.xs.length then
    .inl (.inl (l,task.front.view u l))
  else
    let past := l.drop task.xs.length
    let x := (v.early u.1).play.run l
    let tasks := (v.registry x).data
    if past.length < (HayateGkr.calls task.j task.n).length then
      .inl (.inr (.inl (past,(HayateGkrPrefix.guide task.width task.height).view (u.1,tasks) past)))
    else
      let suffix := past.drop (HayateGkr.calls task.j task.n).length
      let out := (tasks.play u.1).run past
      .inl (.inr (.inr (suffix,task.back.view ((u,x),out) suffix)))

theorem earlier (a : Setup) (lt : raw.length < before task) :
    (fun y => task.render a ((c.paper b v d body).input y) raw) =
      circuit task a body raw := by
  funext y
  rw [Spec.render]
  dsimp only
  erw [ite_eq_left lt]
  rfl

def prefixRead (body : task.P) (ns : Fin task.schedule.length → Outer L)
    (f : Outer L → HayateProfiles.Tape) (enc : X ↪ Bytes) (log : HayateConsistency.Log X) :=
  ∀ j : Fin task.schedule.length, j.val < before task →
    ∃ (p : Page) (u : task.Panel a),
      let past := ((List.ofFn ns).map f).take j.val
      Journal.Written enc log (outer L (ns j)) p ∧
      (p.keys.filterMap (Screen.index (outer L))).drop rc.offset =
        (List.ofFn ns).take (j.val+1) ∧
      rc.pre j p past = some u ∧ Display u.header (Vectors.tables c.original c.pf) ∧
      u.showData = circuit task a body past

theorem prefixLength (ns : Fin task.schedule.length → Outer L)
    (f : Outer L → HayateProfiles.Tape) (j : Fin task.schedule.length) :
    (((List.ofFn ns).map f).take j.val).length = j.val := by
  rw [List.length_take,List.length_map,List.length_ofFn,min_eq_left j.isLt.le]

theorem in_suffix (j : Fin task.schedule.length) (depth : dim plan = (stage i).K.log2)
    (late : ¬ j.val < before task) : ∃ h, j = position task depth h := by
  have len : task.schedule.length = before task + (dim plan+2) := by
    rw [Spec.schedule,Circuit.Replay.bill,List.length_append,List.length_replicate,depth]
    rfl
  refine ⟨⟨j.val - before task,by omega⟩,Fin.ext ?_⟩
  exact (Nat.add_sub_of_le (Nat.le_of_not_lt late)).symm

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
