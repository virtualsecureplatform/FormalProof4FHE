module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFrame
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceStart

@[expose] public section
/-! A successful projected entry yields two consecutive role executions. The key verifier receives this rotation proof's accumulators, and both openings are indexed into the original submitted proof. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate handoffId keyId keySlot mainSlot)
open HayateRustVerifiers (role params setup packet gates opening comparisons head beforeOpening
  finish offset configId countId compareId checkId openId program Present from_path)

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {s : Surface} {x y z : S}

open HayateRustLaunch (Passed)

/-- An application fixes the rotation key in its trusted parameter bundle. -/
def Rotation (m : Model α) (bundle : Value α) :=
  ∀ p, Applied m param bundle p → lifted (p.get 0)

structure Trace (α S : Type) where
  adapted : S
  left : Span α S
  right : Span α S
  leftReturn : Call α
  rightReturn : Call α
  final : S

namespace Trace
variable (e : Trace α S)

structure Accepted (m : Model α) (fx : Effects α S) (s : Surface) (a : Call α) (x y : S) : Prop where
  adapters : Adapts m fx x e.adapted
  front : BoundFront m fx s.kind (a.arg 0) (a.arg 1) (e.left.call.arg 2)
    (submitted s (a.arg 3)) e.adapted e.left.start
  input : Prepared m s (((a.arg 1).get 2).get 0) (a.arg 2) (a.arg 3) (e.left.call.arg 2)
  arguments : Arguments m (a.arg 0) (a.arg 1) (e.left.call.arg 2)
    (submitted s (a.arg 3)) e.left.call
  rotation : e.left.Valid m fx true s.kind
  handoff : Passed s.kind e.left.call e.right.call e.left.values
  next : e.right.start = e.left.stop
  switching : e.right.Valid m fx false s.kind
  switched : fx.leaf "mir::return" e.rightReturn e.right.stop e.final
  retired : fx.leaf "mir::return" e.leftReturn e.final y

end Trace

theorem accepted (cfg : Rotation m (a.arg 0))
    (h : Run library m fx (.body (rootId s)) a x y) :
    ∃ e : Trace α S, e.Accepted m fx s a x y := by
  obtain ⟨u,z,c,pre,front,input,args,rot⟩ := launch h
  obtain ⟨l,lc,lz,left,last⟩ := role_run (b := true) (k := s.kind)
    (fun _ => cfg _ args.parameters) rot
  obtain ⟨v,d,ret,hand,keyRun,done⟩ := handed last
  obtain ⟨q,qd,qs,right,afterKey⟩ := role_run (b := false) (k := s.kind) (by simp) keyRun
  obtain ⟨exit,returned⟩ := key_return afterKey
  rw [← lc,← lz] at front
  rw [← lc] at input args
  rw [← qd] at hand
  exact ⟨⟨u,l,q,ret,exit,v⟩,pre,front,input,args,left,hand,qs,right,returned,done⟩

namespace Trace.Accepted
variable {e : Trace α S} (ok : e.Accepted m fx s a x y)
include ok

theorem submitted_proofs :
    let pf := (submitted s (a.arg 3)).get 1
    e.left.pcs.arg 5 = pf.get (mainSlot s.kind) ∧
      e.right.pcs.arg 5 = (pf.get (keySlot s.kind)).get 5 := by
  dsimp only
  constructor
  · exact ok.rotation.proofArg.trans (congrArg (·.get (mainSlot s.kind)) ok.arguments.payloadArg)
  exact ok.switching.proofArg.trans (congrArg (·.get 5)
    (ok.handoff.packet.trans (congrArg (·.get (keySlot s.kind)) ok.arguments.payloadArg)))

theorem common_setup :
    e.left.call.arg 1 = (a.arg 1).get 2 ∧
      e.right.call.arg 2 = ((a.arg 1).get 2).get 2 :=
  ⟨ok.arguments.setupArg,ok.handoff.key.trans (congrArg (·.get 2) ok.arguments.setupArg)⟩

end Trace.Accepted

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
