module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesSeries

@[expose] public section
/-! Derive gate, extraction and input coordinates from the method order in each loop. -/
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
    {d m r e n s slot h gaps : ℕ} {root page : Stream} {a b data : Bytes}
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
variable {gaps : ℕ}
variable {chunks lead turn : Fin k → List Token} {j : Fin k} {p : ℕ}
def turnList (lead turn : Fin k → List Token) := flatten (fun i => lead i ++ turn i)

structure Turns (key : String) (lead turn : Fin k → List Token) (p n : ℕ) : Prop where
  points : ∀ i, marks key (lead i) = List.replicate p .draw
  products : ∀ i, marks key (turn i) = packetMarks n

theorem advance_shift (o : Offset) (n k : ℕ) :
    advance o k (k*n) = o.shift n k := by
  simp only [advance,Offset.shift,Nat.mul_comm k n]

theorem Turns.line (ok : Turns key lead turn p n) (i : Fin k) :
    Line key (lead i ++ turn i) (p+(n+2)) 1 n := by
  have run := ((draws_only p).line (ok.points i)).join ((packet_marks n).line (ok.products i))
  simpa only [Nat.zero_add] using run

theorem Position.turns (pos : Position key state ts (turnList lead turn ++ rest) d o slot h gaps)
    (ok : Turns key lead turn p n) :
    (∀ i, Located ts (lead i) (d+i.val*(p+(n+2))) ∧
      AtRun state ts (turn i) (d+(i.val*(p+(n+2))+p)) (o.shift n i.val)) ∧
    Position key state ts rest (d+k*(p+(n+2))) (o.shift n k) slot h gaps := by
  constructor
  · intro i
    obtain ⟨tail,here⟩ := pos.series ok.line i
    change Position _ _ _ ((lead i ++ turn i) ++ tail) _ _ _ _ gaps at here
    rw [List.append_assoc,Nat.mul_one,advance_shift] at here
    refine ⟨here.product.located,?_⟩
    have next := (here.step ((draws_only p).line (ok.points i))).product
    rw [advance_zero,Nat.add_assoc] at next
    exact next
  have full := pos.step (Line.chain ok.line)
  rw [Nat.mul_one,advance_shift] at full
  exact full

theorem Position.digits (pos : Position key state ts (flatten chunks ++ rest) d o slot h gaps)
    (read : ∀ i, marks key (chunks i) = List.replicate 8 .draw) :
    (∀ i, Located ts (chunks i) (d+i.val*8)) ∧
      Position key state ts rest (d+k*8) o slot h gaps := by
  refine ⟨pos.point read,?_⟩
  have full := pos.step (Line.chain fun i => (draws_only 8).line (read i))
  rw [Nat.mul_zero,advance_zero] at full
  exact full
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
