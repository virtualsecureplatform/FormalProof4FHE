module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceTable
public import FormalProof4FHE.HasteBoots.HayateRustLaunch

@[expose] public section
/-! Follow every projected vfhe root into its classical verifier. For wired inputs retain the actual resolver output and the nested NAND proof. -/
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

def rootId : Surface → ℕ
  | .direct16 => callDirect.id
  | .batch16 => callBatch.id
  | .nand17 => callPrefix.id
  | .wired17 => callWired.id

def Adapts (m : Model α) (fx : Effects α S) : S → S → Prop := fun x y =>
  ∃ u, (x = u ∨ ∃ c, Run library m fx (.foreign resolver) c x u) ∧
    (u = y ∨ ∃ c, Run library m fx (.foreign nandStatements) c u y)

theorem wrapper (h : Run library m fx (.body (rootId s)) a x y) :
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

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
