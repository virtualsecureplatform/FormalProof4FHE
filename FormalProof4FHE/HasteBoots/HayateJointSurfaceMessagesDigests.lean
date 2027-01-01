module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPosition

@[expose] public section
/-! Separate independent digest queries from parent transcript traffic. -/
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
/-- Only independent digest records are ignored for the slot check.
They remain in the original history and each costs one oracle query. -/
def parentTokens (ts : List Token) :=
  ts.filter fun t => match t with
    | .hash .. => false
    | _ => true

theorem parent_append (ts us : List Token) :
    parentTokens (ts ++ us) = parentTokens ts ++ parentTokens us :=
  List.filter_append _ _

theorem parent_final (state : Buffer) (ts : List Token) :
    state.final (parentTokens ts) = state.final ts := by
  induction ts generalizing state with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> exact ih _

theorem parent_count (ts : List Token) : Draws.count (parentTokens ts) = Draws.count ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [show t :: ts = [t] ++ ts from rfl,parent_append,count_append,count_append,ih]
    cases t <;> rfl

structure Gap (key : String) (ts : List Token) : Prop where
  clean : marks key (parentTokens ts) = []
  bill : spent ts ≤ 2^16

theorem Gap.plain (quiet : marks key ts = []) : Gap key ts := by
  have equal : parentTokens ts = ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [show t :: ts = [t] ++ ts from rfl,marks_append,List.append_eq_nil_iff] at quiet
      rw [show t :: ts = [t] ++ ts from rfl,parent_append,ih quiet.2]
      have h := quiet.1
      cases t <;> first | rfl | contradiction
  refine ⟨by rw [equal];exact quiet,?_⟩
  have le := ((show Mark.Counts [] 0 0 0 from draws_only 0).line quiet).charge
  omega

theorem Gap.parent (gap : Gap key ts) (root : Stream) :
    ∃ page, (Buffer.top root).final ts = .top page ∧
      (fields firstTag page).length = (fields firstTag root).length ∧
      (fields roundTag page).length = (fields roundTag root).length ∧
      (fields multiplicities page).length = (fields multiplicities root).length ∧
      (fields key page).length = (fields key root).length := by
  rw [←parent_final]
  exact ((show Mark.Counts [] 0 0 0 from draws_only 0).line gap.clean).parent _

theorem Gap.draws (gap : Gap key ts) : Draws.count ts = 0 := by
  rw [←parent_count]
  exact ((show Mark.Counts [] 0 0 0 from draws_only 0).line gap.clean).draws

theorem Position.gap {gaps : ℕ} (pos : Position key state ts (body ++ rest) d o slot h gaps)
    (clean : Gap key body) : Position key state ts rest d o slot h (gaps+1) := by
  obtain ⟨pre,root,eq,buf,rfl,rfl,rfl,rfl,cost⟩ := pos
  obtain ⟨page,finish,first,rows,count,next⟩ := clean.parent root
  refine ⟨pre ++ body,page,eq.trans (List.append_assoc ..).symm,?_,?_,?_,count,next,?_⟩
  · rw [Buffer.final_append,buf,finish]
  · rw [count_append,clean.draws,Nat.add_zero]
  · simp only [Buffer.offset,Buffer.outer,first,rows]
  rw [spent_append]
  have limit := clean.bill
  omega
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
