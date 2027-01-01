module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPreamble

@[expose] public section
/-! Fused rotation positions from the order of emitted operations. -/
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

/-- The fused rotation sends one header, the shared section, and one
eighteen-point prelude and product per gate, in gate order. -/
def FusedOrder (ts : List Token) (header : Bytes) (shared : List Token)
    (data : Bytes) (body : List Token) (lead turn : Fin k → List Token) : Prop :=
  ∃ rest last, StartsWithHeader (name .fused k) (secondary .fused k) header ts rest ∧
    Middle (secondary .fused k) k 17 rest shared data body (turnList lead turn ++ last) ∧
    Turns (secondary .fused k) lead turn 18 17 ∧ marks (secondary .fused k) last = []

theorem FusedOrder.placed (run : FusedOrder ts header shared data body lead turn)
    (known : Known w 0 ts) (check : Counted w l body)
    (early : frontDraws k 17 = l.xs.length) (late : k*37 = l.ys.length) :
    Before (.top []) ts (name .fused k) 0 header 0 ∧
    AtRun (.top []) ts shared 0 zeroOffset ∧ AtLookup (.top []) ts body l.xs.length 0 data ∧
    (∀ i, Located ts (lead i) (lateStart l+i.val*37) ∧
      AtRun (.top []) ts (turn i) (lateStart l+(i.val*37+18))
        ((zeroOffset.shift 17 (trials k)).shift 17 i.val)) ∧
    Position (secondary .fused k) (.top []) ts [] (total l) (afterMain false k bits) 1 0 4 := by
  obtain ⟨rest,last,eq,mid,steps,quiet⟩ := run
  obtain ⟨sent,start⟩ := eq.rotation
  obtain ⟨first,child,after⟩ := start.middle mid (secondary_distinct ..) (by decide)
    known (Nat.zero_le _) check (by rw [Nat.zero_add,early])
  obtain ⟨each,close⟩ := after.turns steps
  refine ⟨sent,first,child,each,?_⟩
  rw [total,←late]
  exact (show Position _ _ _ (last ++ []) _ _ _ _ 4 from by rw [List.append_nil];exact close).skip quiet
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
