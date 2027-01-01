module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceOperandWidth

@[expose] public section
/-! Tie the observed operations and opening registers to successful method replies. -/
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

/-- Evidence attached by the actual port implementation. Neither its
indices nor its scheme are chosen by the caller of the readback lemma. -/
def PortReply (T : Type) (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (reg : ArgumentsAt α) (dest : Cursor) :=
  ∃ n b v k, ∃ (f : Span α (Base T)) (op : Opening n),
    reg = argumentsAt f.pcs f.beforePCS.1 ∧ dest = f.stop.1 ∧
    op.Verified obj a w Prod.fst b v k f ∧ op.Sized a w

theorem PortReply.identify (reply : PortReply T obj a w reg dest)
    (expected : reg.Opens obj a w b v k op) :
    ∃ (f : Span α (Base T)) (version : Version) (gates : ℕ),
      reg = argumentsAt f.pcs f.beforePCS.1 ∧ dest = f.stop.1 ∧
      op.Verified obj a w Prod.fst b version gates f ∧ op.Sized a w := by
  obtain ⟨n',b',v',k',f,actual,rfl,rfl,pass,size⟩ := reply
  have other := pass.opens
  cases expected.width_eq other
  cases expected.agree other
  obtain ⟨c,eq,left⟩ := expected.operands
  obtain ⟨d,eq',right⟩ := other.operands
  cases (left.congr (eq.trans eq'.symm)).mode_eq right
  exact ⟨f,v',k',rfl,rfl,pass,size⟩

theorem PortReply.verified (reply : PortReply T obj a w reg dest)
    (expected : reg.Opens obj a w b v k op)
    (accepted : Admitted b v k a w op.request op.proof) :
    ∃ f : Span α (Base T),
      reg = argumentsAt f.pcs f.beforePCS.1 ∧ dest = f.stop.1 ∧
      op.Verified obj a w Prod.fst b v k f ∧ op.Sized a w := by
  obtain ⟨f,_,_,left,right,pass,size⟩ := reply.identify expected
  exact ⟨f,left,right,⟨pass.toReturned,accepted,pass.roots,pass.registered⟩,size⟩

/-- Between ports the ordinary method scripts extend both logs in
lockstep and keep a transcript ending at the actual receiver. -/
inductive Closed (T : Type) (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (origin : Cursor) :
    List (ArgumentsAt α × List Bytes) → List (List Token) → Cursor → Prop
  | nil : Closed T obj a w origin [] [] origin
  | port {regs tapes mid ts xs reg dest}
      (earlier : Closed T obj a w origin regs tapes mid)
      (ordinary : Sent w mid ts reg.receiver xs) (reply : PortReply T obj a w reg dest) :
      Closed T obj a w origin (regs ++ [(reg,xs)]) (tapes ++ [ts]) dest

def Balanced (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (origin : Cursor) (z : State α T) :=
  ∃ previous, Closed T obj a w origin z.2.2.queries.openings z.2.2.tape.closed previous ∧
    Sent w previous z.2.2.tape.pending z.1 z.2.2.queries.pending

theorem balanced_start (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (s : Base T) : Balanced obj a w s.1 (decorate s Book.empty) :=
  ⟨s.1,.nil,Sent.nil _⟩

theorem Balanced.respond (ok : Balanced obj a w origin start)
    (hit : method.Responds obj a w (project start) ans target tag) :
    Balanced obj a w origin (after start target tag) := by
  obtain ⟨previous,closed,sent⟩ := ok
  cases hit with
  | script run => exact ⟨previous,closed,sent.append run.sent⟩
  | @pcs b v k goal task op f args reply doc small before same pass size requests state =>
    have atPort : PortReply T obj a w (argumentsAt args start.1) f.stop.1 := by
      refine ⟨_,_,_,_,f,op,?_,rfl,pass,size⟩
      rw [before]
      exact same
    exact ⟨_,.port closed sent atPort,Sent.nil _⟩

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
