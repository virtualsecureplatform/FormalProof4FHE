module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceEntry

@[expose] public section
/-! Verify the field, parameter profile ID, proof ID, hash suite and parent transcript along one caller chain. -/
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

def prefixPlan := path [1,2,3,4,5,6,7,8,9,10,11]

abbrev AtFront (m : Model α) (fx : Effects α S) (k : Entry) (a : Call α)
    (r : Local α) (t : List (Event (Call α))) := Child library m fx k.outer a r t

/-- Keep the setup, statement argument and payload in the same caller frame. -/
def BoundFront (m : Model α) (fx : Effects α S) (k : Entry)
    (bundle setup data proof : Value α) (x y : S) :=
  ∃ a r t, a.arg 0 = bundle ∧ a.arg 1 = setup ∧ a.arg 2 = data ∧ a.arg 3 = proof ∧
    Record library m k.outer a r t ∧ Chain (AtFront m fx k a r t) prefixPlan x y

theorem profile (front : Chain (AtFront m fx k a r t) prefixPlan x y) :
    Profile m (a.arg 0) (a.arg 1) (a.arg 3) := by
  obtain ⟨_,⟨p₁,_,⟨r₁,_,a₁⟩,c₁⟩,front⟩ := front.next
  obtain ⟨_,⟨p₂,_,⟨_,_,a₂⟩,c₂⟩,front⟩ := front.next
  obtain ⟨_,⟨p₃,_,⟨r₃,_,a₃⟩,c₃⟩,front⟩ := front.next
  obtain ⟨_,⟨p₄,_,⟨r₄,_,a₄⟩,c₄⟩,front⟩ := front.next
  obtain ⟨_,⟨p₅,_,⟨_,e₅,a₅⟩,_⟩,front⟩ := front.next
  obtain ⟨_,⟨p₆,_,⟨_,e₆,a₆⟩,_⟩,front⟩ := front.next
  obtain ⟨_,⟨p₇,_,⟨_,e₇,a₇⟩,_⟩,front⟩ := front.next
  obtain ⟨_,⟨p₈,_,⟨r₈,_,a₈⟩,c₈⟩,front⟩ := front.next
  obtain ⟨_,⟨p₉,_,⟨_,_,a₉⟩,c₉⟩,front⟩ := front.next
  obtain ⟨_,⟨app,_,⟨_,_,msg⟩,sent⟩,front⟩ := front.next
  cases k <;> (

    have setup : r 4 = (a.arg 1).get 0 := a₅.1.symm.trans (Eq.trans e₅ a₅.2.1)
    have proof : r 4 = (a.arg 3).get 0 := a₆.1.symm.trans (Eq.trans e₆ a₆.2.1)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact ⟨p₂.out,p₁.out,⟨p₁,c₁.returns.primitive_call,a₁.1,rfl⟩,
        p₂,c₂.returns.primitive_call,Eq.trans a₂.1 r₁,rfl⟩
    · exact ⟨p₃.out,⟨p₃,c₃.returns.primitive_call,a₃.1,rfl⟩,p₄,c₄.returns.primitive_call,
        Eq.trans a₄.1 r₃,Eq.trans (Eq.symm r₄) setup⟩
    · exact proof.symm.trans setup
    · exact a₇.1.symm.trans (Eq.trans e₇ a₇.2.1)
    · exact ⟨p₉.out,p₈.out,⟨p₈,c₈.returns.primitive_call,a₈.1,rfl⟩,
        p₉,c₉.returns.primitive_call,Eq.trans a₉.1 r₈,rfl⟩
    · exact ⟨app,sent.returns.primitive_call,msg.1,msg.2.1⟩)

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
