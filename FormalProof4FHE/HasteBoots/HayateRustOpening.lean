module
public import FormalProof4FHE.HasteBoots.HayateRustDispatch

@[expose] public section
/-!
# From a deferred opening to its WHIR checks

The query map and the terminal verifier use the submitted stages.
The grouping check and first sumcheck read the corresponding fields
of the embedded WHIR proof. The lifted and plain layouts use
different field numbers.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOpening

open HayateRustCalls HayateRustSource HayateRustEntry HayateRustDispatch

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {α : Type} {m : Model α} {a : Call α} {lifted : Bool}

def wrapper (b : Bool) := if b then lift.id else plain.id
def whir (b : Bool) := if b then liftChecks.id else plainChecks.id
def endpoint (b : Bool) := if b then 9 else 8
def claimsField (b : Bool) := if b then 2 else 1
def openingField (b : Bool) := if b then 3 else 2
def roundField (b : Bool) := if b then 6 else 4

abbrev groups := "pcs::whir::resolve_lift_groups"
abbrev rounds := "pcs::whir::verify_sumcheck_rounds"

def Descriptors (model : Model α) (p : Value α) :=
  ∃ c, model.primitive groups c ∧
    c.arg 0 = p.get 0 ∧ c.arg 1 = p.get 1 ∧ c.arg 2 = p.get 2

def RoundZero (model : Model α) (b : Bool) (p : Value α) :=
  ∃ c, model.primitive rounds c ∧ c.arg 1 = p.get (roundField b) ∧ c.arg 4 = .word 0

theorem read (ok : Accepted m (whir lifted) a) :
    Descriptors m (a.arg 4) ∧ RoundZero m lifted (a.arg 4) := by
  obtain ⟨_,h⟩ := ok.required
  cases lifted <;> (
    obtain ⟨c,⟨_,_,v⟩,pc⟩ := h.one 0 1 rfl
    obtain ⟨d,⟨_,_,w⟩,pd⟩ := h.one 1 2 rfl
    exact ⟨⟨c,pc.primitive_call,v.1,v.2.1,v.2.2.1⟩,⟨d,pd.primitive_call,w.1,w.2.2.2.1⟩⟩)

def PlainArgs (b : Bool) (c : Call α) :=
  c.arg (if b then 5 else 6) = .variant 0 [] ∧ (b = false → c.arg 5 = .flag false)

theorem forwarded (ok : Accepted m (wrapper lifted) a) :
    ∃ c, Accepted m (whir lifted) c ∧ c.arg 0 = a.arg 0 ∧ c.arg 2 = a.arg 2 ∧
      c.arg 3 = a.arg 3 ∧ c.arg 4 = a.arg 4 ∧ PlainArgs lifted c ∧ c.arg (if lifted then 6 else 7) = a.arg 5 := by
  obtain ⟨_,h⟩ := ok.required
  cases lifted
  · obtain ⟨c,⟨_,_,w⟩,pc⟩ := h.one 0 1 rfl
    exact ⟨c,pc,w.1,w.2.1,w.2.2.1,w.2.2.2.1,⟨w.2.2.2.2.2.1,fun _ => w.2.2.2.2.1⟩,w.2.2.2.2.2.2.1⟩
  · obtain ⟨c,⟨_,_,w⟩,pc⟩ := h.one 0 1 rfl
    exact ⟨c,pc,w.1,w.2.1,w.2.2.1,w.2.2.2.1,⟨w.2.2.2.2.1,by simp⟩,w.2.2.2.2.2.1⟩

abbrev challenge := "helper::transcript::impl::get_challenge"
abbrev compare := "core::cmp::PartialEq::ne<GoldilocksExtension6>"

def statement (b : Bool) :=
  if b then "pcs::matrix_weighted::whir::batchfold::statement"
  else "pcs::matrix_weighted::whir::batchfold::plain_statement"

def Fold (model : Model α) (b : Bool) (stages : Value α) :=
  ∃ x s eq, model.primitive challenge x ∧ model.primitive (statement b) s ∧
    s.arg 0 = stages ∧ s.arg (if b then 5 else 3) = x.out ∧ model.primitive compare eq

def Captured (m : Model α) (b : Bool) (f : Call α) (env : Value α) :=
  ∃ rho st c test, m.primitive challenge rho ∧ m.primitive (statement b) st ∧
    st.arg 0 = f.arg 4 ∧ st.arg (if b then 5 else 3) = rho.out ∧
    m.primitive "pcs::matrix_weighted::whir::batchfold::verify_point" c ∧
    c.arg 1 = st.out.get 1 ∧ c.arg 2 = (f.arg (endpoint b)).get (if b then 1 else 0) ∧
    m.primitive compare test ∧ test.arg 1 = c.out.get 1 ∧
    env = .fields [c.out.get 0,f.arg 1]

theorem terminal (ok : Accepted m (foldId lifted) a) :
    Fold m lifted (a.arg 4) ∧
    ∃ v, Accepted m (wrapper lifted) v ∧ v.arg 0 = a.arg 1 ∧ v.arg 2 = a.arg 3 ∧
      v.arg 3 = (a.arg (endpoint lifted)).get (claimsField lifted) ∧
      v.arg 4 = (a.arg (endpoint lifted)).get (openingField lifted) ∧
      Captured m lifted a (v.arg 5) := by
  obtain ⟨_,h⟩ := ok.required
  cases lifted <;> (
    obtain ⟨x,⟨rx,_,_⟩,px⟩ := h.one 2 3 rfl
    obtain ⟨s,⟨rs,_,ss⟩,ps⟩ := h.one 3 4 rfl
    obtain ⟨p,⟨rp,_,sp⟩,pp⟩ := h.one 4 5 rfl
    obtain ⟨test,⟨_,_,ts⟩,pt⟩ := h.one 7 8 rfl
    obtain ⟨v,⟨_,_,ws⟩,pv⟩ := h.one 8 9 rfl
    refine ⟨⟨x,s,test,px.primitive_call,ps.primitive_call,ss.1,?_,
      pt.primitive_call⟩,v,pv,ws.1,ws.2.1,ws.2.2.1,ws.2.2.2.1,
      x,s,p,test,px.primitive_call,ps.primitive_call,ss.1,?_,pp.primitive_call,
      ?_,sp.2.1,pt.primitive_call,?_,?_⟩
    · first | exact Eq.trans ss.2.2.2.1 rx | exact Eq.trans ss.2.2.2.2.2.1 rx
    · first | exact Eq.trans ss.2.2.2.1 rx | exact Eq.trans ss.2.2.2.2.2.1 rx
    · exact Eq.trans sp.1 (congrArg (fun x => Value.get x 1) rs)
    · exact Eq.trans ts.2.1 (congrArg (fun x => Value.get x 1) rp)
    · exact Eq.trans ws.2.2.2.2.1
        (congrArg (fun x => Value.fields [Value.get x 0,a.arg 1]) rp))

def whirProof (b : Bool) (p : Value α) := (p.get 0).get (openingField b)

def Checked (model : Model α) (b : Bool) (params stages proof : Value α) :=
  proof.tag = tag b ∧
  let p := whirProof b proof
  Fold model b stages ∧ Descriptors model p ∧ RoundZero model b p ∧
  ∃ q f w, model.primitive canonical q ∧ q.arg 0 = params ∧ q.arg 1 = stages ∧
    Accepted model (foldId b) f ∧ f.arg 0 = params ∧ f.arg 1 = (params.get 7).get 0 ∧ f.arg 4 = stages ∧
    f.arg (if b then 7 else 6) = q.out ∧ f.arg (endpoint b) = proof.get 0 ∧
    Accepted model (whir b) w ∧ w.arg 0 = f.arg 1 ∧ w.arg 2 = f.arg 3 ∧
    w.arg 3 = (proof.get 0).get (claimsField b) ∧ w.arg 4 = p ∧ PlainArgs b w ∧
    Captured model b f (w.arg (if b then 6 else 7))

theorem checked (profile : Configured lifted (a.arg 0)) (ok : Accepted m dispatch.id a) :
    Checked m lifted (a.arg 0) (a.arg 3) (a.arg 5) := by
  obtain ⟨var,q,f,pq,qp,qs,pf,fp,fi,fs,fq,fo⟩ := batchfold profile ok
  obtain ⟨fold,v,pv,vp,vs,vc,vo,cap⟩ := terminal (lifted := lifted) pf
  obtain ⟨w,pw,wp,ws,wc,wo,plain,env⟩ := forwarded (lifted := lifted) pv
  have ex : w.arg 4 = whirProof lifted (a.arg 5) := by
    rw [wo,vo,endpoint,fo]; rfl
  have h := read (lifted := lifted) pw
  rw [ex] at h
  rw [fs] at fold
  refine ⟨var,fold,h.1,h.2,q,f,w,pq,qp,qs,pf,fp,fi,fs,fq,fo,pw,
    wp.trans vp,ws.trans vs,?_,ex,plain,env.symm ▸ cap⟩
  rw [wc,vc,endpoint,fo]


def Deferred (model : Model α) (params stages proof : Value α) :=
  ∃ d, Accepted model dispatch.id d ∧ d.arg 0 = params ∧ d.arg 3 = stages ∧ d.arg 5 = proof

theorem Deferred.checked {params stages proof : Value α}
    (h : Deferred m params stages proof) (cfg : Configured lifted params) :
    Checked m lifted params stages proof := by
  obtain ⟨d,ok,rfl,rfl,rfl⟩ := h
  exact HayateRustOpening.checked cfg ok

theorem plain_impl (ok : Accepted m plainEntry.id a) :
    Deferred m (a.arg 0) (a.arg 3) (a.arg 4) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨d,⟨_,_,ds⟩,pass⟩ := h.one 0 1 rfl
  exact ⟨d,pass,ds.1,ds.2.2.1,ds.2.2.2.2.1⟩

theorem lift_impl (ok : Accepted m liftEntry.id a) :
    Deferred m (a.arg 0) (a.arg 3) (a.arg 5) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨d,⟨_,_,ds⟩,pass⟩ := h.one 0 1 rfl
  exact ⟨d,pass,ds.1,ds.2.2.1,ds.2.2.2.2.1⟩


theorem plain_entry (ok : Accepted m plainEntryTrait.id a) :
    Deferred m (a.arg 0) (a.arg 3) (a.arg 4) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨d,⟨_,_,ds⟩,pass⟩ := h.one 0 1 rfl
  have e := plain_impl (a := d) pass
  rw [ds.1,ds.2.2.1,ds.2.2.2.1] at e
  exact e

theorem lift_entry (ok : Accepted m liftEntryTrait.id a) :
    Deferred m (a.arg 0) (a.arg 3) (a.arg 5) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨d,⟨_,_,ds⟩,pass⟩ := h.one 0 1 rfl
  have e := lift_impl (a := d) pass
  rw [ds.1,ds.2.2.1,ds.2.2.2.2.1] at e
  exact e

end FormalProof4FHE.HasteBoots.HayateRustOpening
