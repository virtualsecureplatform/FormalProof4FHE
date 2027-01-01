module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesMarks

@[expose] public section
/-! Compute draw positions from the order of packed one-trial and six-trial messages. -/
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
/-- Visible parent operations for one zero check. The sample before
the first message and the mix after it are two separate draws. -/
def packetMarks : ℕ → List Mark
  | 0 => [.draw,.matrix,.draw]
  | n+1 => packetMarks n ++ [.row,.draw]

def copies (xs : List Mark) : ℕ → List Mark
  | 0 => []
  | n+1 => copies xs n ++ xs

def trialMarks (n : ℕ) (many : Bool) : List Mark :=
  if many then .draw :: copies (packetMarks n) 6 else packetMarks n

structure Mark.Counts (xs : List Mark) (d m r : ℕ) : Prop where
  valid : Mark.boundary ∉ xs
  draws : xs.count .draw = d
  first : xs.count .matrix = m
  rounds : xs.count .row = r

variable {xs ys : List Mark}

theorem Mark.Counts.line (ok : Mark.Counts xs d m r) (eq : marks key ts = xs) :
    Line key ts d m r := by
  subst xs
  rw [←ok.draws,←ok.first,←ok.rounds]
  exact marks_line ok.valid

theorem Mark.Counts.append (one : Mark.Counts xs d m r) (two : Mark.Counts ys e n s) :
    Mark.Counts (xs ++ ys) (d+e) (m+n) (r+s) := by
  constructor
  · exact fun mem => (List.mem_append.mp mem).elim one.valid two.valid
  · rw [List.count_append,one.draws,two.draws]
  · rw [List.count_append,one.first,two.first]
  · rw [List.count_append,one.rounds,two.rounds]

theorem Mark.Counts.repeat (ok : Mark.Counts xs d m r) (k : ℕ) :
    Mark.Counts (copies xs k) (k*d) (k*m) (k*r) := by
  induction k with
  | zero => simp [copies];exact ⟨by simp,rfl,rfl,rfl⟩
  | succ k ih =>
    rw [copies,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ih.append ok

theorem draws_only (n : ℕ) : Mark.Counts (List.replicate n .draw) n 0 0 := by
  constructor <;> simp [List.count_replicate]

theorem packet_marks (n : ℕ) : Mark.Counts (packetMarks n) (n+2) 1 n := by
  induction n with
  | zero => exact ⟨by simp [packetMarks],rfl,rfl,rfl⟩
  | succ n ih =>
    have tail : Mark.Counts [.row,.draw] 1 0 1 := ⟨by simp,rfl,rfl,rfl⟩
    exact ih.append tail

theorem single_marks (n : ℕ) : Mark.Counts (trialMarks n false) (n+2) 1 n :=
  packet_marks n

theorem shared_marks (n : ℕ) : Mark.Counts (trialMarks n true) (1+6*(n+2)) 6 (6*n) := by
  have head : Mark.Counts [.draw] 1 0 0 := draws_only 1
  simpa only [trialMarks,ite_true,List.singleton_append,Nat.zero_add,Nat.mul_one] using head.append ((packet_marks n).repeat 6)
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
