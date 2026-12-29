module
public import FormalProof4FHE.HasteBoots.HayateRustEntry

@[expose] public section
/-!
# Non-hiding BatchFold dispatch

Only the public verifier parameters are restricted. The proof tag is
arbitrary. An accepting frame must have inspected the right variant
and passed its inner proof to the corresponding BatchFold verifier.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustDispatch

open HayateRustFlow HayateRustCalls HayateRustSource HayateRustEntry

set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

variable {α : Type}

structure Configured (lifted : Bool) (parameters : Value α) : Prop where
  nonhiding : (parameters.get 6).tag = 0
  scheme : (parameters.get 7).tag = lifted.toNat
  batchfold : (parameters.get 8).tag = 1

def tag (lifted : Bool) := if lifted then 6 else 8
def verifier (lifted : Bool) := if lifted then 12 else 11

def permits (lifted same : Bool) (l : Nat) : Bool :=
  !(11 ≤ l && l ≤ 16) || (same && l == verifier lifted)

/-- Erase all discriminant tests except the three public fields and
the opening proof. For the wrong-tag case, allow *any* unequal value
at each occurrence. -/
def possible (lifted same : Bool) (g : Guard) : Bool :=
  match g.expr with
  | .field 6 (.arg 0) => g.admits 0
  | .field 7 (.arg 0) => g.admits lifted.toNat
  | .field 8 (.arg 0) => g.admits 1
  | .arg 5 =>
    if same then g.admits (tag lifted)
    else !g.positive || g.tags.any (· != tag lifted)
  | _ => true

theorem include_guard {m : Model α} {a : Call α} {lifted : Bool} (r : Local α)
    (profile : Configured lifted (a.arg 0)) (g : Guard)
    (allowed : g.admits (eval m a r g.expr).tag = true) :
    possible lifted ((a.arg 5).tag == tag lifted) g = true := by
  unfold possible
  split
  next e => simpa only [e,eval,profile.nonhiding] using allowed
  next e => simpa only [e,eval,profile.scheme] using allowed
  next e => simpa only [e,eval,profile.batchfold] using allowed
  next e =>
    rw [e] at allowed
    change g.admits (a.arg 5).tag = true at allowed
    split
    next h => rw [← beq_iff_eq.mp h]; exact allowed
    next h =>
      cases hp : g.positive
      · rfl
      · rw [Bool.or_eq_true]
        right
        rw [List.any_eq_true]
        simp only [Guard.admits,hp,beq_iff_eq,List.contains_iff_mem] at allowed
        exact ⟨_,allowed,by simpa using h⟩
  · rfl

private theorem certified (lifted same : Bool) :
    confines (narrow dispatch.code dispatch.guards (possible lifted same))
      (permits lifted same) (dispatch.reachable lifted same) = true := by
  cases lifted <;> cases same <;> decide +kernel


variable {m : Model α} {a : Call α} {lifted : Bool}

theorem selected (profile : Configured lifted (a.arg 0))
    (ok : Accepted m dispatch.id a) :
    (a.arg 5).tag = tag lifted ∧
    ∃ r, Required library m dispatch.id a r ∧
      Invoked library m dispatch.id a r (verifier lifted) := by
  obtain ⟨r,t,h⟩ := ok.record
  let same := (a.arg 5).tag == tag lifted
  have subset : Accepts (narrow dispatch.code dispatch.guards (possible lifted same)) t :=
    accepts_narrow (f := fun b => b.admits (eval m a r b.expr).tag)
      (fun b _ p => include_guard r profile b p) h.control
  obtain ⟨l,mem,c,hc⟩ := present h.order ⟨[9,10,24,25,26,27,28,29,30],[11,12,13,14,15,16]⟩
    (List.mem_of_getElem? (i := 6) rfl)
  have pass : permits lifted same l = true :=
    confined (certified lifted same) subset ⟨l,true,c⟩ hc
  have range : 11 ≤ l ∧ l ≤ 16 := by simp at mem; omega
  have test : (a.arg 5).tag = tag lifted ∧ l = verifier lifted := by
    simpa [permits,same,range.1,range.2] using pass
  refine ⟨test.1,r,?_,?_⟩
  · intro s hs
    obtain ⟨i,hi,x,hx⟩ := present h.order s hs
    exact ⟨i,hi,x,h.args _ _ hx,h.children _ _ hx⟩
  · rw [← test.2]
    exact ⟨c,h.args _ _ hc,h.children _ _ hc⟩

def foldId (lifted : Bool) := if lifted then batchFold.id else batchFoldPlain.id
abbrev canonical := "pcs::matrix_weighted::whir::impl::canonical_stage_queries"

theorem batchfold (profile : Configured lifted (a.arg 0))
    (ok : Accepted m dispatch.id a) :
    (a.arg 5).tag = tag lifted ∧
    ∃ q b : Call α,
      m.primitive canonical q ∧ q.arg 0 = a.arg 0 ∧ q.arg 1 = a.arg 3 ∧
      Accepted m (foldId lifted) b ∧ b.arg 0 = a.arg 0 ∧ b.arg 1 = ((a.arg 0).get 7).get 0 ∧
      b.arg 4 = a.arg 3 ∧
      b.arg (if lifted then 7 else 6) = q.out ∧
      b.arg (if lifted then 9 else 8) = (a.arg 5).get 0 := by
  obtain ⟨eq,r,h,sub⟩ := selected profile ok
  obtain ⟨q,⟨rq,_,args⟩,pq⟩ := h.one 1 2 rfl
  obtain ⟨b,⟨_,_,ys⟩,pb⟩ := sub
  cases lifted
  · exact ⟨eq,q,b,pq.primitive_call,args.1,args.2.1,pb,ys.1,ys.2.1,ys.2.2.2.1,
      Eq.trans ys.2.2.2.2.2.1 rq,ys.2.2.2.2.2.2.2.1⟩
  · exact ⟨eq,q,b,pq.primitive_call,args.1,args.2.1,pb,ys.1,ys.2.1,ys.2.2.2.1,
      Eq.trans ys.2.2.2.2.2.2.1 rq,ys.2.2.2.2.2.2.2.2.1⟩


end FormalProof4FHE.HasteBoots.HayateRustDispatch
