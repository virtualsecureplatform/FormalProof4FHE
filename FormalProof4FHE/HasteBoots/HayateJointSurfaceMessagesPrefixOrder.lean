module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesFusedOrder

@[expose] public section
/-! Positions of the prefix product and its eight final draws. -/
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

def PrefixOrder (k bits : ℕ) (ts : List Token) (header : Bytes) (shared : List Token)
    (data : Bytes) (body product finals : List Token) : Prop :=
  ∃ rest, StartsWithHeader (name .prefixed k) (secondary .prefixed k) header ts rest ∧
    Middle (secondary .prefixed k) k 17 rest shared data body (product ++ finals) ∧
    marks (secondary .prefixed k) product = packetMarks (17+bits) ∧
    marks (secondary .prefixed k) finals = List.replicate 8 .draw

theorem PrefixOrder.placed (run : PrefixOrder k bits ts header shared data body product finals)
    (known : Known w 0 ts) (check : Counted w l body)
    (early : frontDraws k 17 = l.xs.length) (late : 17+bits+2+8 = l.ys.length) :
    Before (.top []) ts (name .prefixed k) 0 header 0 ∧
    AtRun (.top []) ts shared 0 zeroOffset ∧ AtLookup (.top []) ts body l.xs.length 0 data ∧
    Located ts (product ++ finals) (lateStart l) ∧
    AtRun (.top []) ts product (lateStart l) (zeroOffset.shift 17 (trials k)) ∧
    Located ts finals (lateStart l+(17+bits+2)) ∧
    Position (secondary .prefixed k) (.top []) ts [] (total l) (afterMain true k bits) 1 0 4 := by
  obtain ⟨rest,eq,mid,printed,close⟩ := run
  obtain ⟨sent,start⟩ := eq.rotation
  obtain ⟨first,child,after⟩ := start.middle mid (secondary_distinct ..) (by decide)
    known (Nat.zero_le _) check (by rw [Nat.zero_add,early])
  have finish := after.step ((packet_marks _).line printed)
  refine ⟨sent,first,child,after.at_rest,after.product,finish.at_rest,?_⟩
  rw [total,←late,←Nat.add_assoc]
  rw [← List.append_nil finals] at finish
  have endPos := finish.step ((draws_only 8).line close)
  rw [advance_zero] at endPos
  have eq := advance_shift (zeroOffset.shift 17 (trials k)) (17+bits) 1
  rw [Nat.one_mul] at eq
  rw [eq] at endPos
  exact endPos
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
