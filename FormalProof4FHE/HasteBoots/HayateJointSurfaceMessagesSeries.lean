module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesBudget

@[expose] public section
/-! Locate every element of a variable-length Rust method loop in the enclosing history. -/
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
theorem Line.chain (all : ∀ i, Line key (chunks i) d m r) :
    Line key (flatten chunks) (k*d) (k*m) (k*r) := by
  induction k with
  | zero =>
    simp only [flatten,List.ofFn_zero,List.flatten_nil,Nat.zero_mul]
    exact Line.nil key
  | succ k ih =>
    rw [HayateRustSeries.cons,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,
      Nat.add_comm _ d,Nat.add_comm _ m,Nat.add_comm _ r]
    exact (all 0).join (ih (chunks := Fin.tail chunks) fun i => all i.succ)

theorem advance_more (o : Offset) (m r n s : ℕ) :
    advance (advance o m r) n s = advance o (m+n) (r+s) := by
  simp [advance,Nat.add_assoc]

theorem Position.series (pos : Position key state ts (flatten chunks ++ rest) d o slot h gaps)
    (all : ∀ i, Line key (chunks i) e m r) (i : Fin k) :
    ∃ tail, Position key state ts (chunks i ++ tail) (d+i.val*e)
      (advance o (i.val*m) (i.val*r)) slot h gaps := by
  induction k generalizing d o with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [HayateRustSeries.cons,List.append_assoc] at pos
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero,advance_zero]
      exact ⟨_,pos⟩
    | succ i =>
      obtain ⟨tail,here⟩ := ih (chunks := Fin.tail chunks) (pos.step (all 0))
        (fun i => all i.succ) i
      rw [advance_more,Nat.add_assoc] at here
      rw [Fin.val_succ,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,
        Nat.add_comm _ e,Nat.add_comm _ m,Nat.add_comm _ r]
      exact ⟨tail,here⟩

theorem Located.sub (whole : Located ts body d) (part : Located body us e) :
    Located ts us (d+e) := by
  obtain ⟨pre,post,rfl,rfl⟩ := whole
  obtain ⟨a,b,rfl,rfl⟩ := part
  exact ⟨pre ++ a,b ++ post,by simp only [List.append_assoc],count_append _ _⟩

theorem Position.point (pos : Position key state ts (flatten chunks ++ rest) d o slot h gaps)
    (all : ∀ i, marks key (chunks i) = List.replicate n .draw) (i : Fin k) :
    Located ts (chunks i) (d+i.val*n) := by
  obtain ⟨tail,here⟩ := pos.series (fun j => (draws_only n).line (all j)) i
  exact here.product.located
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
