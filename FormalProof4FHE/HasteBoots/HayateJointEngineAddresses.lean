module
public import FormalProof4FHE.HasteBoots.HayateJointEngineSchedule
public import FormalProof4FHE.HasteBoots.HayateJointNativeFiltered
public import FormalProof4FHE.HasteBoots.HayateJointNativeResume

@[expose] public section
/-! Recover every suffix address and all shortened histories
from one list of recorded requests with the prescribed length. -/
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

open ByteOracle (Outer outer)
open Circuit.Replay.Screen (index at_key)
open HayateHistory (Event)
variable {L off : ℕ} {es : List Event} (ns : Fin task.schedule.length → Outer L)

theorem invert {xs : List Bytes}
    (len : (xs.filterMap (index (outer L))).length = xs.length) :
    (xs.filterMap (index (outer L))).map (outer L) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : ∃ y, outer L y = x
    · obtain ⟨y,rfl⟩ := h
      rw [List.filterMap_cons,at_key] at len ⊢
      simp only [List.map_cons, List.cons.injEq, true_and]
      exact ih (Nat.succ.inj len)
    have no : index (outer L) x = none := by unfold index;rw [dite_eq_right h]
    rw [List.filterMap_cons,no,List.length_cons] at len
    exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_of_le
      (List.length_filterMap_le (index (outer L)) xs))) len)

def reports (off : ℕ) (es : List Event) :=
  (drawLog L es).length = off + before task ∧
  List.ofFn ns = (drawLog L es).drop off ++ (b.requests.map Prod.fst).filterMap (index (outer L))

include v d in
theorem report_at {result : Digest} (ok : Fits c.u c.pf)
    (len : (drawLog L es).length = off + before task) :
    c.reports b ns off es ↔
      (drawLog L (b.completed es result)).drop off = List.ofFn ns := by
  have le : off ≤ (drawLog L es).length := by omega
  rw [b.filtered ok (c.bounded_seed b v d),List.drop_append_of_le_length le,reports,
    and_iff_right len,eq_comm]

include v

theorem recorded (depth : dim plan = (stage i).K.log2) (h : c.reports b ns off es) :
    (List.ofFn ns).take (before task) = (drawLog L es).drop off ∧
    ((List.ofFn ns).drop (before task)).map (outer L) = b.requests.map Prod.fst := by
  have len : ((drawLog L es).drop off).length = before task := by
    rw [List.length_drop,h.1,Nat.add_sub_cancel_left]
  have full : task.schedule.length = before task + (dim plan+2) := by
    rw [Spec.schedule,Circuit.Replay.bill,List.length_append,List.length_replicate,depth]
    rfl
  have ts : (List.ofFn ns).drop (before task) =
      (b.requests.map Prod.fst).filterMap (index (outer L)) := by
    rw [h.2,←len,List.drop_append_length]
  refine ⟨?_,?_⟩
  · rw [h.2,←len,List.take_append_length]
  rw [ts]
  apply invert
  rw [←ts,List.length_drop,List.length_ofFn,List.length_map,b.length v,full,
    Nat.add_sub_cancel_left]

theorem alignment (depth : dim plan = (stage i).K.log2) (h : c.reports b ns off es) :
    c.positioned b ns depth := by
  intro j
  have eq := (c.recorded b v ns depth h).2
  have key : j.val < b.requests.length := (b.length v).symm ▸ j.isLt
  have yes : j.val < (((List.ofFn ns).drop (before task)).map (outer L)).length := by
    rw [eq,List.length_map]
    exact key
  have entry := congrArg (fun xs => xs[j.val]?) eq
  rw [List.getElem?_eq_getElem yes,List.getElem_map,List.getElem_drop,List.getElem_ofFn,
    List.getElem?_map,List.getElem?_eq_getElem key] at entry
  change _ = (b.requests[j.val]?.getD _).1
  rw [List.getElem?_eq_getElem key]
  exact Option.some.inj entry

theorem ordered (ok : Fits c.u c.pf) (depth : dim plan = (stage i).K.log2)
    (h : c.reports b ns off es) (j : Fin (dim plan+2)) :
    (((b.page es j).keys.filterMap (index (outer L))).drop off) =
      (List.ofFn ns).take ((position task depth j).val+1) := by
  obtain ⟨left,right⟩ := c.recorded b v ns depth h
  rw [b.page_keys v ok es,List.filterMap_append,← right,← List.map_take,select_map]
  change (drawLog L es ++ _).drop off = (List.ofFn ns).take (before task + j.val+1)
  have le : off ≤ (drawLog L es).length := by rw [h.1];omega
  rw [List.drop_append_of_le_length le,Nat.add_assoc,List.take_add (i := before task),left]

end Context

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
