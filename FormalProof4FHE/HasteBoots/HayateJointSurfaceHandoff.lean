module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRoute

@[expose] public section
/-! Recover the exact key-switch parameters, key, accumulators, masks, bodies and proof from the rotation caller frame. -/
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

theorem leaf {name : String} (h : Run library m fx (.foreign name) a x y) :
    fx.leaf name a x y := by
  cases h with
  | foreign _ l => exact l

theorem key_inner {single : Bool}
    (h : Run library m fx (.body (handoffId single)) a x y) :
    ∃ c, Run library m fx (.body (keyId single)) c x y ∧
      c.arg 1 = a.arg 1 ∧ c.arg 2 = a.arg 2 ∧ c.arg 3 = a.arg 3 ∧
      c.arg 4 = a.arg 4 ∧ c.arg 5 = a.arg 5 ∧ c.arg 6 = a.arg 6 := by
  obtain ⟨r,t,tr,seq⟩ := decompose h
  have ord : Follows (path [1]) t := by cases single <;> exact tr.order
  obtain ⟨_,⟨c,_,⟨_,_,args⟩,call⟩,done⟩ := (seq _ ord).next
  rw [← done.done]
  cases single <;>
    exact ⟨c,call,args.1,args.2.1,args.2.2.1,args.2.2.2.1,args.2.2.2.2.1,args.2.2.2.2.2.1⟩

theorem handed (h : Chain (At m fx true k a r t) (finish true k) x y) :
    ∃ z c exit, Passed k a c r ∧ Run library m fx (.body (role false k)) c x z ∧
      fx.leaf "mir::return" exit z y := by
  cases k
  · obtain ⟨z,⟨q,_,⟨_,_,vs⟩,call⟩,next⟩ := h.next
    obtain ⟨_,⟨exit,_,_,last⟩,done⟩ := next.next
    obtain ⟨c,run,ps,key,acc,masks,bodies,proof⟩ := key_inner (single := true) call
    rw [← done.done]
    exact ⟨z,c,exit,⟨ps.trans vs.1,key.trans vs.2.1,acc.trans vs.2.2.1,
      masks.trans vs.2.2.2.1,bodies.trans vs.2.2.2.2.1,proof.trans vs.2.2.2.2.2.1⟩,run,leaf last⟩
  all_goals
    obtain ⟨z,⟨q,_,⟨_,_,vs⟩,call⟩,next⟩ := h.next
    obtain ⟨_,⟨exit,_,_,last⟩,done⟩ := next.next
    obtain ⟨c,run,ps,key,acc,masks,bodies,proof⟩ := key_inner (single := false) call
    rw [← done.done]
    exact ⟨z,c,exit,⟨ps.trans vs.1,key.trans vs.2.1,acc.trans vs.2.2.1,
      masks.trans vs.2.2.2.1,bodies.trans vs.2.2.2.2.1,proof.trans vs.2.2.2.2.2.1⟩,run,leaf last⟩

theorem key_return (h : Chain (At m fx false k a r t) (finish false k) x y) :
    ∃ exit, fx.leaf "mir::return" exit x y := by
  cases k <;> (
    obtain ⟨_,⟨exit,_,_,last⟩,done⟩ := h.next
    rw [← done.done]
    exact ⟨exit,leaf last⟩)

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
