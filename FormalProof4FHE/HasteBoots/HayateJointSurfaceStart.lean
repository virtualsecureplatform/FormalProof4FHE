module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceProfile

@[expose] public section
/-! The public input adaptation and suite checks end at the exact start state of the rotation verifier. -/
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

structure Arguments (m : Model α) (bundle setup data proof : Value α) (c : Call α) : Prop where
  profile : Profile m bundle setup proof
  parameters : Applied m param bundle (c.arg 0)
  setupArg : c.arg 1 = setup.get 2
  statementsArg : c.arg 2 = data
  payloadArg : c.arg 3 = proof.get 1

theorem outer (h : Run library m fx (.body k.outer) a x y) :
    ∃ z c, BoundFront m fx k (a.arg 0) (a.arg 1) (a.arg 2) (a.arg 3) x z ∧
      Arguments m (a.arg 0) (a.arg 1) (a.arg 2) (a.arg 3) c ∧
      Run library m fx (.body k.inner) c z y := by
  obtain ⟨r,t,tr,seq⟩ := decompose h
  have ord : Follows (prefixPlan ++ path [12]) t := by cases k <;> exact tr.order
  obtain ⟨z,pre,next⟩ := (seq _ ord).split
  obtain ⟨_,⟨c,_,⟨_,_,args⟩,pass⟩,done⟩ := next.next
  have present : Present 11 prefixPlan := by simp [Present,prefixPlan,path]
  obtain ⟨_,_,p,_,⟨ret,_,pa⟩,paramCall⟩ := from_path pre present
  have prof := profile (k := k) pre
  rw [← done.done]
  cases k <;> (
    have eq : r 11 = p.out := ret
    have act : c.arg 0 = r 11 := args.1
    exact ⟨z,c,⟨a,r,t,rfl,rfl,rfl,rfl,tr,pre⟩,⟨prof,⟨p,paramCall.returns.primitive_call,
      pa.1,(act.trans eq).symm⟩,args.2.1,args.2.2.1,args.2.2.2.1⟩,pass⟩)

def Begins (m : Model α) (fx : Effects α S) (s : Surface) (a : Call α) (x y : S) :=
  ∃ u z c, Adapts m fx x u ∧
    BoundFront m fx s.kind (a.arg 0) (a.arg 1) (c.arg 2) (submitted s (a.arg 3)) u z ∧
    Prepared m s (((a.arg 1).get 2).get 0) (a.arg 2) (a.arg 3) (c.arg 2) ∧
    Arguments m (a.arg 0) (a.arg 1) (c.arg 2) (submitted s (a.arg 3)) c ∧
    Run library m fx (.body (role true s.kind)) c z y

theorem begins (h : Run library m fx (.body s.id) a x y) : Begins m fx s a x y := by
  obtain ⟨u,q,pass,h0,h1,pre,h3,adapted⟩ := adapt h
  obtain ⟨z,c,front,entry,run⟩ := outer pass
  have data := entry.statementsArg
  rw [h0,h1,h3,← data] at front entry
  rw [← data] at pre
  exact ⟨u,z,c,adapted,front,pre,entry,run⟩

theorem launch (h : Run library m fx (.body (rootId s)) a x y) :
    Begins m fx s a x y := by
  obtain ⟨c,call,e0,e1,e2,e3⟩ := wrapper (s := s) h
  obtain ⟨u,z,q,first,front,pre,ev,run⟩ := begins call
  rw [e0,e1,e3] at front ev
  rw [e1,e2,e3] at pre
  exact ⟨u,z,q,first,front,pre,ev,run⟩

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
