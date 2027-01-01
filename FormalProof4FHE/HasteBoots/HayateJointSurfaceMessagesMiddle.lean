module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesEnclosed
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesDigests

@[expose] public section
/-! Locate the shared product and linked lookup by composing their local operation patterns. -/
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
open HayateRustSeries (flatten)
variable {chunks lead turn : Fin k → List Token} {j : Fin k} {p : ℕ}
open Caller.Capped (Known quota)
open InputIndexedOracle (World)
open HayateReadProducts (afterMain)
open HayateNative (Batch)
variable {w : World} {paid : ℕ}
    {shared mid extra late : List Token} {batch : Batch} {g bits : ℕ}
def trials (k : ℕ) := if k = 1 then 1 else 6

def frontDraws (k n : ℕ) := if k = 1 then n+2 else 1+6*(n+2)

def frontMarks (k n : ℕ) := trialMarks n (decide (k ≠ 1))

theorem trial_counts (k n : ℕ) :
    Mark.Counts (frontMarks k n) (frontDraws k n) (trials k) (n*trials k) := by
  by_cases eq : k = 1
  · simpa [frontMarks,frontDraws,trials,eq] using single_marks n
  simpa [frontMarks,frontDraws,trials,eq,Nat.mul_comm 6 n] using shared_marks n

/-- A shared product followed by a linked lookup. Intervening writes
may include evaluation vectors and borrow commitments. -/
def Middle (key : String) (k n : ℕ) (ops shared : List Token)
    (data : Bytes) (body late : List Token) :=
  ∃ pre mid flat sources extra,
    ops = pre ++ (shared ++ (mid ++ (linked data flat body sources ++ (extra ++ late)))) ∧
    Gap key pre ∧ marks key shared = frontMarks k n ∧
    Gap key mid ∧ Gap key extra

theorem Position.middle (pos : Position key state ts rest d o slot h 1)
    (run : Middle key k n rest shared data body late)
    (tag : KeyTag key) (prior : slot ≤ 1) (known : Known w paid ts)
    (small : paid ≤ 2^20) (check : Counted w task body)
    (size : d + frontDraws k n = task.xs.length) :
    AtRun state ts shared d o ∧ AtLookup state ts body task.xs.length slot data ∧
    Position key state ts late (lateStart task) (o.shift n (trials k)) (slot+1) h 4 := by
  obtain ⟨pre,mid,flat,sources,extra,rfl,before,printed,passed,after⟩ := run
  have start := pos.gap before
  have next := (start.step ((trial_counts k n).line printed)).gap passed
  rw [size] at next
  obtain ⟨lookup,here⟩ := next.lookup tag prior known small check
  exact ⟨start.product,lookup,here.gap after⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
