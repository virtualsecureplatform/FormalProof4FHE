module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBalancedStack

@[expose] public section
/-! Recover the two port invocations and their ordinary histories directly from the raw run. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Caller
open HayateRustCalls (Call Value)
open HayateLocations (Version)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateFlow (Cursor)
open ByteOracle.Xof.Deferred (Request)
open HayateGeometryLayout renaming native → rowLayout
variable {α S T : Type} {b b' : Bool} {v v' : Version} {k k' n n' : ℕ}
    {obj : Setup → Bool → Value α} {a : Setup} {w : World} {c : Call α} {cur : Cursor}
    {q : Request n} {q' : Request n'} {pf pf' : Vectors.Proof}
    {op : Opening n} {op' : Opening n'} {reg : ArgumentsAt α}
open MachineCode.Erasure (State Base Book Note project after decorate instrument)
open HayateRustTokens (Token)
open Wire (Bytes)
open Logged (Sent Router)
variable {origin mid dest : Cursor} {start stop : State α T} {target : Base T}
    {ts us : List Token} {xs ys : List Bytes} {tag : Note α} {method : Logged.Method α T}
    {ans : HayateRustUllbcCall.Reply} {router : Router α T} {lib : MachineCode.Imports (Base T)}
    {i j : Nat} {mem : HayateRustUllbcHeap.Heap} {req : HayateRustUllbcCall.Request}
open MachineCode.Erasure (watch written)
open Logged (firstTokens secondTokens)
variable {regs : List (ArgumentsAt α × List Bytes)} {tapes : List (List Token)}
    {left right : ArgumentsAt α}

theorem Closed.empty_eq (path : Closed T obj a w origin regs tapes dest)
    (empty : regs = []) : dest = origin ∧ tapes = [] := by
  cases path with
  | nil => exact ⟨rfl,rfl⟩
  | port => simp at empty

theorem Closed.last (path : Closed T obj a w origin regs tapes dest)
    {before : List (ArgumentsAt α × List Bytes)}
    (eq : regs = before ++ [(reg,xs)]) :
    ∃ earlier ts mid, Closed T obj a w origin before earlier mid ∧
      Sent w mid ts reg.receiver xs ∧ PortReply T obj a w reg dest ∧
      tapes = earlier ++ [ts] := by
  cases path with
  | nil => simp at eq
  | port prev issued reply =>
    obtain ⟨same,last⟩ := List.append_inj eq (by
      have := congrArg List.length eq
      simpa only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using this)
    simp only [List.cons.injEq,Prod.mk.injEq,and_true] at last
    obtain ⟨rfl,rfl⟩ := last
    subst before
    exact ⟨_,_,_,prev,issued,reply,rfl⟩

theorem Balanced.pair (ok : Balanced obj a w origin stop)
    (receipt : watch stop = CallLog.pair left right xs ys) :
    ∃ middle last,
      Sent w origin (firstTokens stop) left.receiver xs ∧ PortReply T obj a w left middle ∧
      Sent w middle (secondTokens stop) right.receiver ys ∧ PortReply T obj a w right last := by
  obtain ⟨d,done,_⟩ := ok
  have eq : stop.2.2.queries.openings = [(left,xs)] ++ [(right,ys)] :=
    congrArg CallLog.openings receipt
  obtain ⟨earlier,us,middle,prev,second,key,tape⟩ := done.last eq
  obtain ⟨init,ts,c,empty,first,main,h⟩ := prev.last (before := []) (reg := left) (xs := xs) rfl
  obtain ⟨rfl,rfl⟩ := empty.empty_eq rfl
  subst earlier
  refine ⟨middle,d,?_,main,?_,key⟩
  · rw [firstTokens,written,tape]
    exact first
  rw [secondTokens,written,tape]
  exact second

/-- A log with a pair of entries fixes both ports, the operations run
before each port, and the receiver used for the switch. -/
theorem Balanced.identified (ok : Balanced obj a w origin stop)
    (receipt : watch stop = CallLog.pair left right xs ys)
    (first : left.Opens obj a w true v k op) (second : right.Opens obj a w false v k op')
    (main : Admitted true v k a w op.request op.proof)
    (key : Admitted false v k a w op'.request op'.proof) :
    ∃ f g : Span α (Base T),
      left = argumentsAt f.pcs f.beforePCS.1 ∧ right = argumentsAt g.pcs g.beforePCS.1 ∧
      op.Verified obj a w Prod.fst true v k f ∧ op'.Verified obj a w Prod.fst false v k g ∧
      op.Sized a w ∧ op'.Sized a w ∧ Sent w origin (firstTokens stop) f.beforePCS.1 xs ∧
      Sent w f.stop.1 (secondTokens stop) g.beforePCS.1 ys := by
  obtain ⟨mid,last,one,rot,two,sw⟩ := ok.pair receipt
  obtain ⟨f,rfl,rfl,verified,sized⟩ := rot.verified first main
  obtain ⟨g,rfl,rfl,passed,fit⟩ := sw.verified second key
  exact ⟨f,g,rfl,rfl,verified,passed,sized,fit,one,two⟩

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
