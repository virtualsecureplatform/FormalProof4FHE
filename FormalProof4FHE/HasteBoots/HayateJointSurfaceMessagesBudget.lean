module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesHeaders

@[expose] public section
/-! Bound the two ordinary operation histories by the registered circuit schedules. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option exponentiation.threshold 1024

open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustTokens (Token)
open HayatePayload (Stream fields)
open HayatePackedMessages (Offset)
open HayateRustPrime (firstTag roundTag)
open HayateRustGkr (multiplicities)
namespace Caller.Messages
open Accounting (spent spent_append queries)
variable {key : String} {ts us vs pre post body : List Token} {t : Token}
    {d m r e n s slot h : ℕ} {root page : Stream} {a b data : Bytes}
    {state : Buffer} {o : Offset}
open HayateRustGkr (sourceName expanded)
variable {flat sources : Bytes} {inner : Stream}
open HayateReadProducts renaming start → zeroOffset
variable {rest tail : List Token} {x y : ℕ} {idx : Offset}
open HayateLocations (Version)
open HayateParentBytes (name secondary)
open NativeBatch (parentLabel)
variable {v : Version} {k : ℕ} {op : Opening n}
open Circuit.Replay (Spec)
variable {i : Fin 6} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {l : Circuit.Replay.Rotation k} {q : Circuit.Replay.Key k}
def total (task : Spec i k goal) := lateStart task + task.ys.length

theorem total_limit (task : Spec i k goal) : total task ≤ 2^18 := by
  have bound := task.budget.1
  simp only [Circuit.Replay.bill,Circuit.calls,List.length_append] at bound
  unfold total lateStart
  omega

theorem Position.bill {gaps : ℕ} (pos : Position key state ts [] (total task) o slot h gaps) :
    spent ts ≤ 2^19 + 6*slot + gaps*2^16 := by
  have count := total_limit task
  have le := pos.done.2.1
  omega

/-- A conservative bound allows one lookup on the first role and
charges both recorded slots on the second role. Each role has four
bounded intervals where independent digest queries are permitted. -/
theorem joint_bill
    (one : Position key (.top []) ts [] (total l) o 1 0 4)
    (two : Position key (beginKey op ts) us [] (total q) idx 2 1 4) :
    spent ts + spent us ≤ 2^20 + 2^19 + 18 := by
  have a := one.bill
  have b := two.bill
  omega
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
