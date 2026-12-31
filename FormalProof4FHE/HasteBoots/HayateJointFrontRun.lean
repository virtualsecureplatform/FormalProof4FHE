module
public import FormalProof4FHE.HasteBoots.HayateJointFlowPrefix

@[expose] public section
/-! A Rust circuit prefix is followed by a single deferred
opening. Recover its log and claim slot directly from the token trace. -/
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

def early {task : Spec (Vectors.index main) k goal}
    (draw : Fin task.schedule.length → Outer L) := (List.ofFn draw).take (before task)

theorem early_length : (early draw).length = before task := by
  rw [early,List.length_take,List.length_ofFn,min_eq_left]
  rw [Spec.schedule,Circuit.Replay.bill,List.length_append]
  exact Nat.le_add_right _ _

def slot (main : Bool) := if main then 0 else 1

def frontRun (main : Bool) {task : Spec (Vectors.index main) k goal}
    (draw : Fin task.schedule.length → Outer L) (w : World) (keys : List (Hash L))
    (x y : HayateFlow.Cursor) :=
  y.parent = none ∧ y.children < 4 ∧
    ∃ (ts : List Token) (xs : List Bytes), Trace w x ts y xs ∧
      (∀ t ∈ ts, misses parentLabel t) ∧
      (∀ k ∈ xs, ¬HayateDomains.challenge k → reported L keys k) ∧
      HayateCallList.effective xs = (early draw).map (outer L)

structure Earlier (main : Bool) {task : Spec (Vectors.index main) k goal}
    (rc : ReaderConfig task a L) (draw : Fin task.schedule.length → Outer L)
    (w : World) (keys : List (Hash L)) (y : HayateFlow.Cursor)
    (es : List HayateHistory.Event) : Prop where
  pages : Aligned L (enc L) (receipt w keys) rc.offset (early draw)
  uses : (values parentLabel y.current).length = slot main
  regular : Regular (enc L) (receipt w keys) y.children y.current es
  count : (drawLog L es).length = rc.offset + before task
  start : (drawLog L es).drop rc.offset = early draw

theorem frontRun.before_call (run : frontRun main draw w keys x y)
    (init : Ready L (enc L) (receipt w keys) x rc.offset (slot main)) :
    ∃ es, Earlier main rc draw w keys y es := by
  obtain ⟨top,_,ts,xs,trace,skip,log,order⟩ := run
  have entries : CircuitFlow.Logged (enc L) (receipt w keys) w xs :=
    fun k hk no => (log k hk no).stored w
  obtain ⟨pages,used,es,regular,count,eq⟩ :=
    CircuitFlow.through trace init entries top skip order
  rw [early_length] at count
  exact ⟨_,pages,used,regular,count,eq⟩

theorem Earlier.order (h : Earlier main rc draw w keys y es)
    {b : (load req w a pf).Process}
    (eq : b.requests.map Prod.fst = ((List.ofFn draw).drop (before task)).map (outer L)) :
    (load req w a pf).reports b draw rc.offset es := by
  refine ⟨h.count,?_⟩
  rw [eq,select_map,h.start,early,List.take_append_drop]

theorem Earlier.lookup (h : Earlier main rc draw w keys y es)
    (j : Fin task.schedule.length) (lt : j.val < before task) :
    ∃ p, Journal.Written (enc L) (receipt w keys) (outer L (draw j)) p ∧
      (p.keys.filterMap (Screen.index (outer L))).drop rc.offset =
        (List.ofFn draw).take (j.val+1) := by
  have eq : (early draw)[j.val]? = some (draw j) := by
    rw [early,List.getElem?_take_of_lt lt,
      List.getElem?_eq_getElem (by rw [List.length_ofFn];exact j.isLt),
      List.getElem_ofFn]
  obtain ⟨p,read,keys⟩ := h.pages j.val _ eq
  rw [early,List.take_take,min_eq_left lt] at keys
  exact ⟨p,read,keys⟩

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
