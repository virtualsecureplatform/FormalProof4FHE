module
public import FormalProof4FHE.HasteBoots.HayateRustEntry

@[expose] public section
/-!
# The two paths to the lookup and packed verifiers

Direct decompositions use the virtual comparison proof. Fused
decompositions reach the same algebra routine through the stacked
comparison verifier. A checked packed subclaim uses the subclaim
returned by that particular ZeroCheck call.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustChecks

open HayateRustCalls HayateRustSource HayateRustEntry

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {α : Type} {m : Model α} {a : Call α}

abbrev child := "snarks::packed_extension_lookup::canonical::mult_gkr::child_mult"
abbrev draw := "snarks::packed_extension_lookup::canonical::mult_gkr::verifier::top_products"
abbrev finish := "snarks::packed_extension_lookup::finish_child"

def lookupId (batch : Bool) := if batch then stackedAlgebra.id else algebra.id

def Comparison (model : Model α) (batch : Bool) (p : Value α) :=
  ∃ c x y z w, Accepted model (lookupId batch) c ∧ c.arg 5 = p ∧
    Returns library model ((library (lookupId batch)).sites 2).target x ∧
    x.arg 1 = c.arg 1 ∧ x.arg 2 = c.arg 2 ∧
    model.primitive child y ∧ y.arg 1 = p.get 0 ∧
    model.primitive draw z ∧ model.primitive finish w

theorem algebra_check (batch : Bool) (ok : Accepted m (lookupId batch) a) :
    Comparison m batch (a.arg 5) := by
  obtain ⟨_,h⟩ := ok.required
  cases batch <;> (
    obtain ⟨x,⟨_,_,xs⟩,px⟩ := h.one 1 2 rfl
    obtain ⟨y,⟨_,_,ys⟩,py⟩ := h.one 3 4 rfl
    obtain ⟨z,_,pz⟩ := h.one 4 5 rfl
    obtain ⟨w,_,pw⟩ := h.one 11 16 rfl
    exact ⟨a,x,y,z,w,ok,rfl,px,xs.1,xs.2.1,py.primitive_call,ys.1,
      pz.primitive_call,pw.primitive_call⟩)

theorem virtual_check (ok : Accepted m lookup.id a) : Comparison m false (a.arg 5) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨x,⟨_,_,xs⟩,px⟩ := h.one 0 1 rfl
  have eq : x.arg 5 = a.arg 5 := xs.2.2.2.2.1
  rw [← eq]
  exact algebra_check false px

theorem stacked_check (ok : Accepted m stacked.id a) : Comparison m true (a.arg 6) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨x,⟨_,_,xs⟩,px⟩ := h.one 1 2 rfl
  have eq : x.arg 5 = a.arg 6 := xs.2.2.2.2.1
  rw [← eq]
  exact algebra_check true px

def directId (paired : Bool) := if paired then pair.id else single.id
def batchId (paired : Bool) := if paired then batchPair.id else batchSingle.id
def batchProof (paired : Bool) := if paired then 5 else 4

abbrev digits := "snarks::packed_decomposition::impl::num_digits"
abbrev special := "snarks::packed_decomposition::canonical::gkr::is_goldilocks_radix8"
abbrev borrowCount := "snarks::packed_decomposition::canonical::gkr::virtual_borrow_count"
abbrev appendMessage := "helper::transcript::impl::append_message"

def Counted (model : Model α) (paired : Bool) (cfg proof : Value α) :=
  ∃ count, model.primitive borrowCount count ∧
    Applied model digits cfg (count.arg 0) ∧ Applied model special cfg (count.arg 1) ∧
    count.arg 2 = .flag paired ∧ count.arg 3 = .word (proof.get 0).len

def Submitted (model : Model α) (value : Value α) :=
  ∃ c, model.primitive appendMessage c ∧ c.arg 2 = value

theorem direct_check (paired : Bool) (ok : Accepted m (directId paired) a) :
    Counted m paired (a.arg 1) (a.arg 5) ∧ Submitted m ((a.arg 5).get 0) ∧
      Comparison m false ((a.arg 5).get 1) := by
  obtain ⟨r,h⟩ := ok.required
  cases paired <;> (
    first
    | obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := h.one 1 2 rfl
      obtain ⟨b,⟨rb,_,bs⟩,pb⟩ := h.one 2 3 rfl
      obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 3 4 rfl
      obtain ⟨app,⟨_,_,xs⟩,pa⟩ := h.one 4 5 rfl
      obtain ⟨q,⟨_,_,qs⟩,pq⟩ := h.one 5 6 rfl
    | obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := h.one 0 2 rfl
      obtain ⟨b,⟨rb,_,bs⟩,pb⟩ := h.one 1 3 rfl
      obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 2 4 rfl
      obtain ⟨app,⟨_,_,xs⟩,pa⟩ := h.one 3 5 rfl
      obtain ⟨q,⟨_,_,qs⟩,pq⟩ := h.one 4 6 rfl
    refine ⟨⟨c,pc.primitive_call,⟨d,pd.primitive_call,ds.1,Eq.trans (Eq.symm rd) cs.1.symm⟩,
        ⟨b,pb.primitive_call,bs.1,Eq.trans (Eq.symm rb) cs.2.1.symm⟩,cs.2.2.1,cs.2.2.2.1⟩,
      ⟨app,pa.primitive_call,xs.2.1⟩,?_⟩
    have eq : q.arg 5 = (a.arg 5).get 1 := qs.2.2.2.2.1
    rw [← eq]
    exact virtual_check pq)

theorem batch_check (paired : Bool) (ok : Accepted m (batchId paired) a) :
    Comparison m true ((a.arg (batchProof paired)).get 1) ∧
    Submitted m ((a.arg (batchProof paired)).get 2) := by
  obtain ⟨_,h⟩ := ok.required
  cases paired <;> (
    obtain ⟨q,⟨_,_,qs⟩,pq⟩ := h.one 1 2 rfl
    obtain ⟨app,⟨_,_,xs⟩,pa⟩ := h.one 2 3 rfl
    refine ⟨?_,app,pa.primitive_call,xs.2.1⟩
    have solved := stacked_check (m := m) (a := q) pq
    exact Eq.mp (congrArg (Comparison m true) qs.2.2.2.2.2.1) solved)


abbrev first := "sumcheck::packed_zero::check_first"
abbrev reduce := "sumcheck::packed_zero::reduce"
abbrev subclaim := "sumcheck::packed_zero::impl::check"

def ZeroRounds (model : Model α) (shape proof : Value α) :=
  ∃ firstCall raw rest, model.primitive first firstCall ∧ firstCall.arg 0 = shape ∧
    firstCall.arg 2 = proof.get 0 ∧ model.primitive reduce raw ∧ raw.arg 1 = shape ∧
    raw.arg 2 = proof.get 0 ∧ Accepted model packedRounds.id rest ∧
    rest.arg 2 = raw.out.get 2 ∧ rest.arg 3 = proof.get 1

theorem zero_rounds (ok : Accepted m zeroRounds.id a) :
    ZeroRounds m (a.arg 1) (a.arg 2) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨x,⟨_,_,xs⟩,px⟩ := h.one 1 2 rfl
  obtain ⟨y,⟨ry,_,ys⟩,py⟩ := h.one 3 4 rfl
  obtain ⟨z,⟨_,_,zs⟩,pz⟩ := h.one 4 5 rfl
  exact ⟨x,y,z,px.primitive_call,xs.1,xs.2.2.1,py.primitive_call,ys.1,ys.2.1,pz,
    zs.1.trans (congrArg (fun q : Value α => q.get 2) ry),zs.2.1⟩

theorem zero_check (ok : Accepted m zero.id a) :
    ZeroRounds m (a.arg 1) (a.arg 2) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨v,⟨_,_,vs⟩,pv⟩ := h.one 0 1 rfl
  have h₁ : v.arg 1 = a.arg 1 := vs.1
  have h₂ : v.arg 2 = a.arg 2 := vs.2.1
  rw [← h₁,← h₂]
  exact zero_rounds pv

def Terminal (model : Model α) (proof factors : Value α) :=
  ∃ z c, Accepted model zero.id z ∧ z.arg 2 = proof ∧ ZeroRounds model (z.arg 1) proof ∧
    model.primitive subclaim c ∧ c.arg 0 = z.out ∧ c.arg 2 = factors

theorem terminal {z c : Call α} (hz : Accepted m zero.id z)
    (hc : m.primitive subclaim c) (same : c.arg 0 = z.out) :
    Terminal m (z.arg 2) (c.arg 2) :=
  ⟨z,c,hz,rfl,zero_check hz,hc,same,rfl⟩

def Product (model : Model α) (proof : Value α) :=
  Terminal model (proof.get 0) (proof.get 1)

theorem product (ok : Accepted m relation.id a) : Product m (a.arg 3) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨z,⟨rz,_,zs⟩,pz⟩ := h.one 0 1 rfl
  obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 1 2 rfl
  have h₁ : z.arg 2 = (a.arg 3).get 0 := zs.2.1
  have h₂ : c.arg 2 = (a.arg 3).get 1 := cs.2.2.1
  unfold Product
  rw [← h₁,← h₂]
  exact terminal pz pc.primitive_call (cs.1.trans rz)

theorem hadamard_check (ok : Accepted m hadamard.id a) : Product m (a.arg 4) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 0 1 rfl
  have eq : c.arg 3 = a.arg 4 := cs.2.2.1
  rw [← eq]
  exact product pc

def Monomial (model : Model α) (proof : Value α) :=
  ∃ factors, Terminal model (proof.get 0) factors

theorem monomial_check (ok : Accepted m monomial.id a) : Monomial m (a.arg 7) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨z,⟨rz,_,zs⟩,pz⟩ := h.one 1 3 rfl
  obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 3 5 rfl
  have eq : z.arg 2 = (a.arg 7).get 0 := zs.2.1
  unfold Monomial
  rw [← eq]
  exact ⟨_,terminal pz pc.primitive_call (cs.1.trans rz)⟩

theorem prefix_check (ok : Accepted m prefixMono.id a) : Monomial m (a.arg 6) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨z,⟨rz,_,zs⟩,pz⟩ := h.one 2 4 rfl
  obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 4 6 rfl
  have eq : z.arg 2 = (a.arg 6).get 0 := zs.2.1
  unfold Monomial
  rw [← eq]
  exact ⟨_,terminal pz pc.primitive_call (cs.1.trans rz)⟩

def Accumulator (model : Model α) (proof : Value α) :=
  ∃ c, model.primitive "snarks::packed_accumulator::accepted_cmux" c ∧ c.arg 3 = proof

theorem accumulator_check (ok : Accepted m accumulator.id a) :
    Accumulator m (a.arg 5) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 2 3 rfl
  exact ⟨c,pc.primitive_call,cs.2.2.2.1⟩


end FormalProof4FHE.HasteBoots.HayateRustChecks
