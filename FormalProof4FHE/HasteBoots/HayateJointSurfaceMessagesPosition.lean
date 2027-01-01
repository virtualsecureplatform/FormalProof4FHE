module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesLinked

@[expose] public section
/-! Follow parent prefixes through a sequence of translated method invocations. -/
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
/-- State just before the remaining suffix of a role. Keep the parent
slot counters and the ordinary query charge on the very same prefix. -/
def Position (key : String) (state : Buffer) (ts rest : List Token)
    (d : ℕ) (o : Offset) (slot h : ℕ) (gaps : ℕ := 0) : Prop :=
  ∃ pre root, ts = pre ++ rest ∧ state.final pre = .top root ∧
    Draws.count pre = d ∧ (Buffer.top root).offset = o ∧
    (fields multiplicities root).length = slot ∧ (fields key root).length = h ∧
    spent pre ≤ 2*d + 6*slot + gaps*2^16

def advance (o : Offset) (m r : ℕ) : Offset := ⟨o.first + m,o.rounds + r⟩

theorem advance_zero (o : Offset) : advance o 0 0 = o := rfl

theorem Position.beginning (key : String) (ts : List Token) :
    Position key (.top []) ts ts 0 zeroOffset 0 0 :=
  ⟨[],[],rfl,rfl,rfl,rfl,rfl,rfl,le_refl _⟩

variable {gaps : ℕ}

theorem Position.product (pos : Position key state ts (body ++ rest) d o slot h gaps) :
    AtRun state ts body d o := by
  obtain ⟨pre,root,eq,buf,time,idx,_⟩ := pos
  exact ⟨pre,rest,eq.trans (List.append_assoc ..).symm,time,by rw [buf];rfl,by rw [buf,idx]⟩

theorem Position.at_rest (pos : Position key state ts rest d o slot h gaps) :
    Located ts rest d := by
  obtain ⟨pre,root,eq,_,time,_⟩ := pos
  exact ⟨pre,[],by rw [List.append_nil];exact eq,time⟩

theorem Position.step (pos : Position key state ts (body ++ rest) d o slot h gaps)
    (front : Line key body e m r) :
    Position key state ts rest (d+e) (advance o m r) slot h gaps := by
  obtain ⟨pre,root,eq,buf,rfl,rfl,rfl,rfl,cost⟩ := pos
  obtain ⟨page,finish,first,rows,count,next⟩ := front.parent root
  refine ⟨pre ++ body,page,eq.trans (List.append_assoc ..).symm,?_,?_,?_,count,next,?_⟩
  · rw [Buffer.final_append,buf,finish]
  · rw [count_append,front.draws]
  · simp only [Buffer.offset,Buffer.outer,advance,first,rows]
  rw [spent_append]
  have limit := front.charge
  omega

theorem Position.skip (pos : Position key state ts (body ++ rest) d o slot h gaps)
    (quiet : marks key body = []) :
    Position key state ts rest d o slot h gaps :=
  pos.step ((show Mark.Counts [] 0 0 0 from draws_only 0).line quiet)

theorem Position.done (pos : Position key state ts [] d o slot h gaps) :
    Draws.count ts = d ∧ spent ts ≤ 2*d + 6*slot + gaps*2^16 ∧
    ∃ root, state.final ts = .top root ∧ (Buffer.top root).offset = o ∧
      (fields multiplicities root).length = slot ∧ (fields key root).length = h := by
  obtain ⟨pre,root,eq,buf,time,idx,count,next,paid⟩ := pos
  rw [List.append_nil] at eq
  subst ts
  exact ⟨time,paid,root,buf,idx,count,next⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
