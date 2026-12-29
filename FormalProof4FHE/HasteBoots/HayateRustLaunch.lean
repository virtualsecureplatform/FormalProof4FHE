module
public import FormalProof4FHE.HasteBoots.HayateRustVerifiers
public import FormalProof4FHE.HasteBoots.HayateRustAccepted

@[expose] public section
/-!
# Entry and handoff on one state sequence

Preserve the exact subcalls of the release verifier. The wired front
end feeds the returned statements into the same conversion invoked by
the NAND entry. The key stage receives the original public key and the
accumulators of this rotation proof.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLaunch

open HayateRustCalls HayateRustRun HayateRustFlow HayateRustChain HayateRustSource
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate handoffId keyId keySlot)
open HayateRustVerifiers (role finish At)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {s : Surface} {k : Entry} {x y z : S}

def Adapts (m : Model α) (fx : Effects α S) : S → S → Prop := fun x y =>
  ∃ u, (x = u ∨ ∃ c, Run library m fx (.foreign resolver) c x u) ∧
    (u = y ∨ ∃ c, Run library m fx (.foreign nandStatements) c u y)

theorem wrapper (h : Run library m fx (.body s.compiled) a x y) :
    ∃ c, Run library m fx (.body s.id) c x y ∧
      c.arg 0 = a.arg 0 ∧ c.arg 1 = a.arg 1 ∧ c.arg 2 = a.arg 2 ∧ c.arg 3 = a.arg 3 := by
  obtain ⟨r,t,tr,seq⟩ := decompose h
  have order : Follows (path [1]) t := by cases s <;> exact tr.order
  obtain ⟨_,⟨c,_,⟨_,_,args⟩,call⟩,end'⟩ := (seq _ order).next
  rw [← end'.done]
  cases s <;> exact ⟨c,call,args.1,args.2.1,args.2.2.1,args.2.2.2.1⟩

theorem nand (h : Run library m fx (.body v17.id) a x y) :
    ∃ u c, Run library m fx (.body general.id) c u y ∧
      c.arg 0 = a.arg 0 ∧ c.arg 1 = a.arg 1 ∧
      Mapped m (((a.arg 1).get 2).get 0) (a.arg 2) (c.arg 2) ∧ c.arg 3 = a.arg 3 ∧
      ∃ v, Run library m fx (.foreign nandStatements) v x u := by
  obtain ⟨r,t,tr,seq⟩ := decompose h
  obtain ⟨u,⟨v,_,⟨ret,_,args⟩,op⟩,next⟩ := (seq (path [1,2]) tr.order).next
  obtain ⟨_,⟨c,_,⟨_,_,feed⟩,run⟩,end'⟩ := next.next
  rw [← end'.done]
  have eq : r 1 = v.out := ret
  exact ⟨u,c,run,feed.1,feed.2.1,
    ⟨v,op.returns.primitive_call,args.1,args.2.1,args.2.2.1,eq.symm.trans feed.2.2.1.symm⟩,
    feed.2.2.2.1,v,op⟩

theorem adapt (h : Run library m fx (.body s.id) a x y) :
    ∃ u c, Run library m fx (.body s.kind.outer) c u y ∧
      c.arg 0 = a.arg 0 ∧ c.arg 1 = a.arg 1 ∧
      Prepared m s (((a.arg 1).get 2).get 0) (a.arg 2) (a.arg 3) (c.arg 2) ∧
      c.arg 3 = submitted s (a.arg 3) ∧ Adapts m fx x u := by
  cases s
  · exact ⟨x,a,h,rfl,rfl,rfl,rfl,x,.inl rfl,.inl rfl⟩
  · exact ⟨x,a,h,rfl,rfl,rfl,rfl,x,.inl rfl,.inl rfl⟩
  · obtain ⟨u,c,run,ps,setup,map,pf,call⟩ := nand h
    exact ⟨u,c,run,ps,setup,map,pf,x,.inl rfl,.inr call⟩
  · obtain ⟨r,t,tr,seq⟩ := decompose h
    obtain ⟨u,⟨v,_,⟨ret,_,args⟩,op⟩,next⟩ := (seq (path [1,2]) tr.order).next
    obtain ⟨_,⟨q,_,⟨_,_,feed⟩,pass⟩,done⟩ := next.next
    rw [done.done] at pass
    obtain ⟨z,c,run,ps,setup,map,pf,call⟩ := nand pass
    have cfg : q.arg 1 = a.arg 1 := feed.2.1
    have val : r 1 = v.out := ret
    have eq : q.arg 2 = r 1 := feed.2.2.1
    rw [cfg,eq,val] at map
    exact ⟨z,c,run,ps.trans feed.1,setup.trans cfg,
      ⟨v.out,⟨v,op.returns.primitive_call,args.1,args.2.1,args.2.2.1,rfl⟩,map⟩,
      pf.trans feed.2.2.2.1,u,.inr ⟨v,op⟩,.inr call⟩
def prefixPlan := path [1,2,3,4,5,6,7,8,9,10,11]
abbrev AtFront (m : Model α) (fx : Effects α S) (k : Entry) (a : Call α)
    (r : Local α) (t : List (Event (Call α))) := Child library m fx k.outer a r t

def Front (m : Model α) (fx : Effects α S) (k : Entry) (x y : S) :=
  ∃ a r t, Chain (AtFront m fx k a r t) prefixPlan x y

/-- Retain the public bundle and setup passed to the transcript constructor. -/
def BoundFront (m : Model α) (fx : Effects α S) (k : Entry)
    (bundle setup : Value α) (x y : S) :=
  ∃ a r t, a.arg 0 = bundle ∧ a.arg 1 = setup ∧ Chain (AtFront m fx k a r t) prefixPlan x y

theorem BoundFront.forget {bundle setup : Value α}
    (h : BoundFront m fx k bundle setup x y) : Front m fx k x y := by
  obtain ⟨a,r,t,_,_,chain⟩ := h
  exact ⟨a,r,t,chain⟩

theorem outer (h : Run library m fx (.body k.outer) a x y) :
    ∃ z c, BoundFront m fx k (a.arg 0) (a.arg 1) x z ∧
      Enters m k (a.arg 0) (a.arg 1) (a.arg 2) (a.arg 3) c ∧
      Run library m fx (.body k.inner) c z y := by
  have profile := (enters k h.returns).choose_spec.profile
  obtain ⟨r,t,tr,seq⟩ := decompose h
  have ord : Follows (prefixPlan ++ path [12]) t := by cases k <;> exact tr.order
  obtain ⟨z,pre,next⟩ := (seq _ ord).split
  obtain ⟨_,⟨c,_,⟨_,_,args⟩,pass⟩,done⟩ := next.next
  have present : HayateRustVerifiers.Present 11 prefixPlan := by
    simp [HayateRustVerifiers.Present,prefixPlan,path]
  obtain ⟨_,_,p,_,⟨ret,_,pa⟩,paramCall⟩ := HayateRustVerifiers.from_path pre present
  rw [← done.done]
  cases k <;> (
    have eq : r 11 = p.out := ret
    have act : c.arg 0 = r 11 := args.1
    exact ⟨z,c,⟨a,r,t,rfl,rfl,pre⟩,⟨profile,⟨p,paramCall.returns.primitive_call,
      pa.1,(act.trans eq).symm⟩,args.2.1,args.2.2.1,args.2.2.2.1,pass.returns⟩,pass⟩)

def Begins (m : Model α) (fx : Effects α S) (s : Surface) (a : Call α) (x y : S) :=
  ∃ u z c, Adapts m fx x u ∧ BoundFront m fx s.kind (a.arg 0) (a.arg 1) u z ∧
    Evidence m s (a.arg 0) (a.arg 1) (a.arg 2) (a.arg 3) c ∧
    Run library m fx (.body (role true s.kind)) c z y

theorem begins (h : Run library m fx (.body s.id) a x y) : Begins m fx s a x y := by
  obtain ⟨u,q,pass,h0,h1,pre,h3,adapted⟩ := adapt h
  obtain ⟨z,c,front,entry,run⟩ := outer pass
  rw [h0,h1] at front
  rw [h0,h1,h3] at entry
  have roles := HayateRustRoles.roles s.kind entry.accepted
  rw [entry.setupArg,entry.payloadArg] at roles
  exact ⟨u,z,c,adapted,front,⟨entry.statementsArg.symm ▸ pre,
    entry.statementsArg.symm ▸ entry,roles,roles.both⟩,run⟩

theorem launch {compiled : Bool}
    (h : Run library m fx (.body (if compiled then s.compiled else s.id)) a x y) :
    Begins m fx s a x y := by
  cases compiled
  · exact begins h
  · obtain ⟨c,call,e0,e1,e2,e3⟩ := wrapper (s := s) h
    obtain ⟨u,z,q,first,second,ev,run⟩ := begins call
    rw [e0,e1] at second
    rw [e0,e1,e2,e3] at ev
    exact ⟨u,z,q,first,second,ev,run⟩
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

def preparedOutput (k : Entry) (r : Local α) (i : Nat) : Value α :=
  match k with
  | .direct16 => (r 8).get (4+i)
  | .batch => (r 24).get i
  | .general17 => (r 30).get i

structure Passed (k : Entry) (a c : Call α) (r : Local α) : Prop where
  parameter : c.arg 1 = (a.arg 0).get 8
  key : c.arg 2 = (a.arg 1).get 2
  input : c.arg 3 = (a.arg 3).get 3
  masks : c.arg 4 = preparedOutput k r 0
  bodies : c.arg 5 = preparedOutput k r 1
  packet : c.arg 6 = (a.arg 3).get (keySlot k)

theorem handed (h : Chain (At m fx true k a r t) (finish true k) x y) :
    ∃ z c exit, Passed k a c r ∧ Run library m fx (.body (role false k)) c x z ∧
      fx.leaf "mir::return" exit z y := by
  cases k
  · obtain ⟨z,⟨q,_,⟨_,_,vs⟩,call⟩,next⟩ := h.next
    obtain ⟨_,⟨exit,_,_,last⟩,done⟩ := next.next
    obtain ⟨c,run,ps,key,acc,masks,bodies,proof⟩ := key_inner (single := true) call
    rw [← done.done]
    exact ⟨z,c,exit,⟨ps.trans vs.1,key.trans vs.2.1,acc.trans vs.2.2.1,
      masks.trans vs.2.2.2.1,bodies.trans vs.2.2.2.2.1,proof.trans vs.2.2.2.2.2.1⟩,run,HayateRustOrdinary.leaf last⟩
  all_goals
    obtain ⟨z,⟨q,_,⟨_,_,vs⟩,call⟩,next⟩ := h.next
    obtain ⟨_,⟨exit,_,_,last⟩,done⟩ := next.next
    obtain ⟨c,run,ps,key,acc,masks,bodies,proof⟩ := key_inner (single := false) call
    rw [← done.done]
    exact ⟨z,c,exit,⟨ps.trans vs.1,key.trans vs.2.1,acc.trans vs.2.2.1,
      masks.trans vs.2.2.2.1,bodies.trans vs.2.2.2.2.1,proof.trans vs.2.2.2.2.2.1⟩,run,HayateRustOrdinary.leaf last⟩

theorem key_return (h : Chain (At m fx false k a r t) (finish false k) x y) :
    ∃ exit, fx.leaf "mir::return" exit x y := by
  cases k <;> (
    obtain ⟨_,⟨exit,_,_,last⟩,done⟩ := h.next
    rw [← done.done]
    exact ⟨exit,HayateRustOrdinary.leaf last⟩)
end FormalProof4FHE.HasteBoots.HayateRustLaunch
