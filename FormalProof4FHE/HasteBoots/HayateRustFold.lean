module
public import FormalProof4FHE.HasteBoots.HayateRustRounds

@[expose] public section
/-!
# Data passed to the sparse BatchFold checks

The two dimension tests dominate the row challenge. The statement
calculation is the source of the running claim, and the returned sum is
the right-hand side of the extension-field comparison.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustFold

open HayateRustCalls HayateRustSource HayateRustEntry HayateRustDispatch HayateRustOpening
  HayateRustRounds

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {α : Type} {m : Model α} {a : Call α} {lifted : Bool}

def coeffIndex (b : Bool) := if b then 1 else 0
def rhoIndex (b : Bool) := if b then 5 else 3
def gammaIndex (b : Bool) := if b then 8 else 7
def tablesIndex (b : Bool) := if b then 5 else 3

abbrev point := "pcs::matrix_weighted::whir::batchfold::verify_point"

def Driven (model : Model α) (b : Bool) (params stages inner : Value α) :=
  Value.word (inner.get (coeffIndex b)).len = (base b params).get 0 ∧
  ∃ rho st c test,
    model.primitive challenge rho ∧
    model.primitive (statement b) st ∧ st.arg 0 = stages ∧ st.arg (rhoIndex b) = rho.out ∧
    model.primitive point c ∧ c.arg 1 = st.out.get 1 ∧ c.arg 2 = inner.get (coeffIndex b) ∧
    model.primitive compare test ∧ test.arg 1 = c.out.get 1

theorem run (ok : Accepted m (foldId lifted) a) :
    ((a.arg (endpoint lifted)).get (claimsField lifted)).len =
        (a.arg (tablesIndex lifted)).len ∧
    Driven m lifted (a.arg 1) (a.arg 4) (a.arg (endpoint lifted)) := by
  obtain ⟨r,h⟩ := ok.required
  cases lifted <;> (
    obtain ⟨_,⟨_,eq,dim⟩,_⟩ := h.one 0 1 rfl
    obtain ⟨_,⟨_,same,ts⟩,_⟩ := h.one 1 2 rfl
    obtain ⟨x,⟨rx,_,_⟩,px⟩ := h.one 2 3 rfl
    obtain ⟨s,⟨rs,_,ss⟩,ps⟩ := h.one 3 4 rfl
    obtain ⟨c,⟨rc,_,cs⟩,pc⟩ := h.one 4 5 rfl
    obtain ⟨v,⟨_,_,vs⟩,pv⟩ := h.one 7 8 rfl
    refine ⟨Value.word.inj (ts.1.symm.trans (Eq.trans same ts.2.1)),
      dim.1.symm.trans (Eq.trans eq dim.2.1),x,s,c,v,
      px.primitive_call,ps.primitive_call,ss.1,?_,pc.primitive_call,?_,cs.2.1,
      pv.primitive_call,?_⟩
    · first
      | exact Eq.trans ss.2.2.2.1 rx
      | exact Eq.trans ss.2.2.2.2.2.1 rx
    · exact Eq.trans cs.1 (congrArg (fun x => Value.get x 1) rs)
    · exact Eq.trans vs.2.1 (congrArg (fun x => Value.get x 1) rc))

theorem driven {params stages proof : Value α}
    (ok : Checked m lifted params stages proof) :
    Driven m lifted ((params.get 7).get 0) stages (proof.get 0) := by
  obtain ⟨_,_,_,_,_,f,_,_,_,_,hf,_,bind,src,_,arg,_⟩ := ok
  have h := (run (lifted := lifted) hf).2
  rw [bind,src,arg] at h
  exact h

end FormalProof4FHE.HasteBoots.HayateRustFold
