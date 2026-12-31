module
public import FormalProof4FHE.HasteBoots.HayateJointEnginePaper
public import FormalProof4FHE.HasteBoots.HayateRustAccess

@[expose] public section
/-! The BatchFold tapes are precisely the suffix of
the role schedule after packed, sumcheck and lookup messages.
Each index corresponds to a recorded outer query. -/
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

def position (task : Spec i k goal) {n : ℕ} (depth : n = (stage i).K.log2)
    (j : Fin (n+2)) : Fin task.schedule.length :=
  ⟨before task + j.val,by
    simp only [Spec.schedule,Circuit.Replay.bill,List.length_append,List.length_replicate,before]
    omega⟩

theorem suffix (task : Spec i k goal) {n : ℕ} (depth : n = (stage i).K.log2)
    (f : Fin task.schedule.length → HayateProfiles.Tape) :
    HayateDraws.take (n+2) ((List.ofFn f).drop (before task)) =
      f ∘ position task depth := by
  have len : task.schedule.length = before task + (n+2) := by
    rw [Spec.schedule,Circuit.Replay.bill,List.length_append,List.length_replicate,depth]
    rfl
  have e : (List.ofFn f).drop (before task) = List.ofFn (f ∘ position task depth) := by
    apply List.ext_getElem
    · rw [List.length_drop,List.length_ofFn,List.length_ofFn,len]
      omega
    intro j _ _
    rw [List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
    rfl
  rw [e]
  simpa only [List.append_nil] using HayateRustAccess.read_raw (f ∘ position task depth) []

open ByteOracle
open ByteOracle.Xof (response)
variable {L : ℕ} (ns : Fin task.schedule.length → Outer L)

def positioned (depth : dim plan = (stage i).K.log2) :=
  ∀ j, outer L (ns (position task depth j)) = (b.callAt j).1

theorem enough (depth : dim plan = (stage i).K.log2)
    (link : c.positioned b ns depth)
    (safe : ∀ j, ¬ HayateStops.short (response L c.W (ns j))) :
    b.safe (HayateDraws.take (dim plan+2)
      ((List.ofFn (response L c.W ∘ ns)).drop (before task))) := by
  rw [suffix task depth]
  intro j
  refine ⟨?_,safe _⟩
  change response L c.W (ns (position task depth j)) = _
  rw [response,link j]

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
