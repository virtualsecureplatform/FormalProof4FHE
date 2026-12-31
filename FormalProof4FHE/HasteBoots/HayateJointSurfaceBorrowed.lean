module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGates

@[expose] public section
/-! Both direct decompositions check the borrow vector length and post that same vector before entering the algebra proof. -/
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

open HayateRustChecks (digits special borrowCount Submitted directId)
open HayateRustDirect (decomp)

def Counted (m : Model α) (b : Bool) (cfg proof : Value α) :=
  ∃ c, m.primitive borrowCount c ∧ Applied m digits cfg (c.arg 0) ∧
    Applied m special cfg (c.arg 1) ∧ c.arg 2 = .flag b ∧
    c.arg 3 = .word (proof.get 0).len ∧ c.out.tag = 1

theorem required {i : ℕ} (h : Record library m i a r t) : Required library m i a r := by
  intro s mem
  obtain ⟨l,h1,c,hc⟩ := present h.order s mem
  exact ⟨l,h1,c,h.args l c hc,h.children l c hc⟩

theorem invoked {i l : ℕ} (h : Record library m i a r t) (atSite : ∃ e ∈ t, e.letter = l) :
    Invoked library m i a r l := by
  obtain ⟨e,mem,rfl⟩ := atSite
  exact ⟨e.data,(h.each e mem).2⟩

theorem borrow_test (h : Record library m (directId b) a r t) : (r 4).tag = 1 := by
  cases b
  · have tests := single.tests (f := fun g => g.admits (eval m a r g.expr).tag) h.control
    have pass := tests 0 (by decide) ⟨28,29,.ret 4,true,[1]⟩ rfl
    simpa [Guard.admits,eval] using pass
  · have tests := pair.tests (f := fun g => g.admits (eval m a r g.expr).tag) h.control
    have pass := tests 0 (by decide) ⟨37,38,.ret 4,true,[1]⟩ rfl
    simpa [Guard.admits,eval] using pass

theorem borrow_checked (h : Returns library m (.body (directId b)) a) :
    Counted m b (a.arg 1) (a.arg 5) ∧ Submitted m ((a.arg 5).get 0) := by
  obtain ⟨r,t,rec'⟩ := h.record
  have plan := required rec'
  have pass := borrow_test rec'
  cases b <;> (
    first
    | obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := plan.one 1 2 rfl
      obtain ⟨q,⟨rq,_,qs⟩,pq⟩ := plan.one 2 3 rfl
      obtain ⟨c,⟨rc,_,cs⟩,pc⟩ := plan.one 3 4 rfl
      obtain ⟨app,⟨_,_,xs⟩,pa⟩ := plan.one 4 5 rfl
    | obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := plan.one 0 2 rfl
      obtain ⟨q,⟨rq,_,qs⟩,pq⟩ := plan.one 1 3 rfl
      obtain ⟨c,⟨rc,_,cs⟩,pc⟩ := plan.one 2 4 rfl
      obtain ⟨app,⟨_,_,xs⟩,pa⟩ := plan.one 3 5 rfl
    have ret : r 4 = c.out := rc
    rw [ret] at pass
    exact ⟨⟨c,pc.primitive_call,⟨d,pd.primitive_call,ds.1,Eq.trans (Eq.symm rd) cs.1.symm⟩,
      ⟨q,pq.primitive_call,qs.1,Eq.trans (Eq.symm rq) cs.2.1.symm⟩,cs.2.2.1,cs.2.2.2.1,pass⟩,
      ⟨app,pa.primitive_call,xs.2.1⟩⟩)

theorem Span.Valid.borrowed {f : Span α S} (ok : f.Valid m fx b .direct16) :
    let cfg := f.values (configId b .direct16)
    let proof := comparisons b f.call
    Applied m (decomp b) ((setup b f.call).get 0) cfg ∧
      Counted m b cfg proof ∧ Submitted m (proof.get 0) := by
  obtain ⟨d,_,_,arg,out,run⟩ := configured ok.first
  refine ⟨⟨d,run.returns.primitive_call,arg,out.symm⟩,?_⟩
  obtain ⟨v,_,⟨_,_,args⟩,sub⟩ := ok.compare
  have fact := borrow_checked (b := b) (a := v) (m := m)
    (by cases b <;> exact sub.returns)
  have eq : v.arg 1 = f.values (configId b .direct16) := by cases b <;> exact args.1
  have hp : v.arg 5 = comparisons b f.call := by cases b <;> exact args.2.2.2.2.1
  rw [eq,hp] at fact
  exact fact

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
