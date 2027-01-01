module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPrefixOrder

@[expose] public section
/-! Switch positions from the completed rotation and the order of switch operations. -/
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
variable {header : Bytes} {last product finals : List Token}

/-- All digit rounds precede the switch shared product. The remaining
products come after the linked lookup, one per gate. -/
def KeyOrder (v : Version) (us : List Token) (header : Bytes) (chunks : Fin k → List Token)
    (shared : List Token) (data : Bytes) (body : List Token) (lead turn : Fin k → List Token) :=
  ∃ rest last, StartsWithHeader (secondary v k) (secondary v k) header us (flatten chunks ++ rest) ∧
    (∀ i, marks (secondary v k) (chunks i) = List.replicate 8 .draw) ∧
    Middle (secondary v k) k 7 rest shared data body (turnList lead turn ++ last) ∧
    Turns (secondary v k) lead turn 0 7 ∧ marks (secondary v k) last = []

theorem KeyOrder.placed (run : KeyOrder v us header chunks shared data body lead turn)
    (first : Position (secondary v k) (.top []) ts [] (total l) o 1 0 4)
    (known : Known w (spent ts) us) (check : Counted w q body)
    (early : digitDraws k + frontDraws k 7 = q.xs.length) (late : k*9 = q.ys.length)
    (op : Opening l.r) :
    Before (beginKey op ts) us (secondary v k) 0 header 0 ∧
    Located us (flatten chunks) 0 ∧ (∀ i, Located us (chunks i) (i.val*8)) ∧
    AtRun (beginKey op ts) us shared (digitDraws k) o ∧
    AtLookup (beginKey op ts) us body q.xs.length 1 data ∧
    (∀ i, AtRun (beginKey op ts) us (turn i) (lateStart q+i.val*9)
      ((o.shift 7 (trials k)).shift 7 i.val)) ∧
    Position (secondary v k) (beginKey op ts) us [] (total q)
      ((o.shift 7 (trials k)).shift 7 k) 2 1 4 := by
  obtain ⟨rest,last,eq,read,mid,steps,quiet⟩ := run
  have tag := secondary_distinct v k
  obtain ⟨sent,start⟩ := StartsWithHeader.switch (first.transfer tag us op) tag eq
  obtain ⟨points,here⟩ := start.digits read
  simp only [Nat.zero_add,←digit_count] at here
  have small : spent ts ≤ 2^20 := by have := first.bill;omega
  obtain ⟨front,child,after⟩ := here.middle mid tag (by decide) known small check early
  obtain ⟨each,close⟩ := after.turns steps
  refine ⟨sent,start.product.located,?_,front,child,fun i => (each i).2,?_⟩
  · simpa only [Nat.zero_add] using points
  rw [total,←late]
  rw [←List.append_nil last] at close
  exact close.skip quiet
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
