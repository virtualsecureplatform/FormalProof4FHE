module
public import FormalProof4FHE.HasteBoots.HayateRustOpening
public import FormalProof4FHE.HasteBoots.HayateRustChecks

@[expose] public section
/-!
# Direct V16 proof projections and the two joint openings

The length tested in the decomposition, the length sent to the
witness-group predicate and the length supplied to the stage builder
come from the same vector. The group check and WHIR use the same
opening. The exported disjunction describes the real short circuit
when the vector is empty.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustDirect

open HayateRustCalls HayateRustSource HayateRustEntry HayateRustChecks HayateRustOpening

set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {α : Type} {m : Model α} {a : Call α}

abbrev groupCheck := "pcs::matrix_weighted::whir::impl::deferred_witness_group"
abbrev rotStage := "snarks::packed_pbs::canonical::build_role0_virtual_stage_claims"
abbrev keyStage :=
  "snarks::packed_key_switch::canonical::protocol::build_role2_virtual_stage_claims"
abbrev keyDigits := "snarks::packed_key_switch::impl::digits"

def decomp (rotation : Bool) := if rotation then "snarks::packed_pbs::impl::decomposition"
  else "snarks::packed_key_switch::impl::decomposition"

def publicOracles (rotation : Bool) :=
  if rotation then "snarks::packed_bootstrap_key::canonical::public_oracles"
  else "snarks::packed_key_switch::canonical::public_oracles"

def early (rotation : Bool) (d : Nat) :=
  if rotation then (2*d % 2^64 + 2) % 2^64 else (d+1) % 2^64

def Group (model : Model α) (params opening : Value α) (e keys late : Nat) :=
  ∃ call, model.primitive groupCheck call ∧
    call.arg 0 = params ∧ call.arg 1 = opening ∧ call.arg 2 = .word e ∧
    call.arg 3 = .word keys ∧ call.arg 4 = .word late

def Loaded (model : Model α) (rotation : Bool) (params setup key : Value α) :=
  ∃ c, model.primitive (publicOracles rotation) c ∧ c.arg 0 = params.get 2 ∧
    c.arg 1 = (if rotation then setup.get 1 else setup) ∧ key = c.out

def Slices (model : Model α) (rotation : Bool)
    (params setup decomposition opening : Value α) :=
  ∃ cfg d key, Applied model (decomp rotation) (setup.get 0) cfg ∧
    (if rotation then Applied model digits cfg d
     else Applied model keyDigits (setup.get 0) d) ∧
    Loaded model rotation params setup key ∧
    Counted model rotation cfg decomposition ∧
    Submitted model (decomposition.get 0) ∧ Comparison model false (decomposition.get 1) ∧
    let late := (decomposition.get 0).len
    late = 0 ∨ Group model (params.get 0) opening (early rotation d.num) key.len late

def MainStages (model : Model α) (p proof : Value α) :=
  ∃ b h g ac mono, model.primitive rotStage b ∧
    Accepted model hadamard.id h ∧ h.arg 4 = proof.get 4 ∧ b.arg 5 = h.out ∧
    Accepted model pair.id g ∧ g.arg 5 = proof.get 5 ∧ b.arg 6 = g.out ∧
    Accepted model accumulator.id ac ∧ ac.arg 3 = proof.get 3 ∧ ac.arg 5 = proof.get 6 ∧
    b.arg 7 = ac.out ∧ Accepted model monomial.id mono ∧ mono.arg 7 = proof.get 7 ∧
    b.arg 8 = mono.out ∧ b.arg 3 = .word ((proof.get 5).get 0).len ∧
    Deferred model (p.get 0) b.out (proof.get 8)

def SwitchingStages (model : Model α) (p proof : Value α) :=
  ∃ b prod g, model.primitive keyStage b ∧
    Accepted model relation.id prod ∧ prod.arg 3 = proof.get 2 ∧ b.arg 4 = prod.out ∧
    Accepted model single.id g ∧ g.arg 5 = proof.get 3 ∧ b.arg 5 = g.out ∧
    b.arg 2 = .word ((proof.get 3).get 0).len ∧
    Deferred model (p.get 0) b.out (proof.get 5)

theorem main_slices (ok : Accepted m direct.id a) :
    Slices m true (a.arg 0) (a.arg 1) ((a.arg 3).get 5) ((a.arg 3).get 8) := by
  obtain ⟨r,h⟩ := ok.required
  obtain ⟨cfg,⟨rc,_,cs⟩,pc⟩ := h.one 4 5 rfl
  obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := h.one 5 6 rfl
  obtain ⟨k,⟨rk,_,ks⟩,pk⟩ := h.one 11 12 rfl
  obtain ⟨g,⟨_,_,gs⟩,pg⟩ := h.one 13 14 rfl
  have facts := direct_check true (m := m) (a := g) pg
  have ge : g.arg 1 = r 5 := gs.1
  have gp : g.arg 5 = (a.arg 3).get 5 := gs.2.2.2.2.1
  rw [ge,gp] at facts
  refine ⟨r 5,r 6,r 12,⟨cfg,pc.primitive_call,cs.1,Eq.symm rc⟩,?_,
    ⟨k,pk.primitive_call,ks.1,ks.2.1,rk⟩,facts.1,facts.2.1,facts.2.2,?_⟩
  · exact ⟨d,pd.primitive_call,ds.1,Eq.symm rd⟩
  rcases h.either 17 18 19 rfl with fired | skipped
  · obtain ⟨c,⟨_,_,b⟩,pass⟩ := fired
    exact .inr ⟨c,pass.primitive_call,b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1⟩
  · obtain ⟨c,⟨_,eq,xs⟩,_⟩ := skipped
    exact .inl (Value.word.inj (xs.1.symm.trans (Eq.trans eq xs.2.1)))

theorem key_slices (ok : Accepted m key.id a) :
    Slices m false (a.arg 1) (a.arg 2) ((a.arg 6).get 3) ((a.arg 6).get 5) := by
  obtain ⟨r,h⟩ := ok.required
  obtain ⟨d,⟨rd,_,ds⟩,pd⟩ := h.one 2 3 rfl
  obtain ⟨cfg,⟨rc,_,cs⟩,pc⟩ := h.one 3 5 rfl
  obtain ⟨k,⟨rk,_,ks⟩,pk⟩ := h.one 6 8 rfl
  obtain ⟨g,⟨_,_,gs⟩,pg⟩ := h.one 8 10 rfl
  have facts := direct_check false (m := m) (a := g) pg
  have ge : g.arg 1 = r 5 := gs.1
  have gp : g.arg 5 = (a.arg 6).get 3 := gs.2.2.2.2.1
  rw [ge,gp] at facts
  refine ⟨r 5,r 3,r 8,⟨cfg,pc.primitive_call,cs.1,Eq.symm rc⟩,?_,
    ⟨k,pk.primitive_call,ks.1,ks.2.1,rk⟩,facts.1,facts.2.1,facts.2.2,?_⟩
  · exact ⟨d,pd.primitive_call,ds.1,Eq.symm rd⟩
  rcases h.either 12 14 15 rfl with fired | skipped
  · obtain ⟨c,⟨_,_,b⟩,pass⟩ := fired
    exact .inr ⟨c,pass.primitive_call,b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1⟩
  · obtain ⟨c,⟨_,eq,xs⟩,_⟩ := skipped
    exact .inl (Value.word.inj (xs.1.symm.trans (Eq.trans eq xs.2.1)))


theorem main_stages (ok : Accepted m direct.id a) : MainStages m (a.arg 0) (a.arg 3) := by
  obtain ⟨r,h⟩ := ok.required
  obtain ⟨had,⟨rh,_,hs⟩,ph⟩ := h.one 12 13 rfl
  obtain ⟨g,⟨rg,_,gs⟩,pg⟩ := h.one 13 14 rfl
  obtain ⟨ac,⟨ra,_,acs⟩,pa⟩ := h.one 14 15 rfl
  obtain ⟨mono,⟨rm,_,ms⟩,pm⟩ := h.one 15 16 rfl
  obtain ⟨b,⟨rb,_,bs⟩,pb⟩ := h.one 16 17 rfl
  refine ⟨b,had,g,ac,mono,pb.primitive_call,ph,hs.2.2.1,bs.2.2.2.2.1.trans rh,
    pg,gs.2.2.2.2.1,bs.2.2.2.2.2.1.trans rg,pa,acs.2.2.1,acs.2.2.2.2.1,
    bs.2.2.2.2.2.2.1.trans ra,pm,ms.2.2.2.2.2.1,bs.2.2.2.2.2.2.2.1.trans rm,bs.2.2.2.1,?_⟩
  rcases h.either 18 20 21 rfl with plain | lift
  · obtain ⟨d,⟨_,_,ds⟩,pd⟩ := plain
    have dp : d.arg 0 = (a.arg 0).get 0 := ds.1
    have db : d.arg 3 = b.out := ds.2.2.1.trans rb
    have dv : d.arg 4 = (a.arg 3).get 8 := ds.2.2.2.1
    rw [← dp,← db,← dv]
    exact plain_entry pd
  · obtain ⟨d,⟨_,_,ds⟩,pd⟩ := lift
    have dp : d.arg 0 = (a.arg 0).get 0 := ds.1
    have db : d.arg 3 = b.out := ds.2.2.1.trans rb
    have dv : d.arg 5 = (a.arg 3).get 8 := ds.2.2.2.2.1
    rw [← dp,← db,← dv]
    exact lift_entry pd

theorem key_stages (ok : Accepted m key.id a) :
    SwitchingStages m (a.arg 1) (a.arg 6) ∧ Monomial m ((a.arg 6).get 4) := by
  obtain ⟨r,h⟩ := ok.required
  obtain ⟨prod,⟨rp,_,ps⟩,pp⟩ := h.one 7 9 rfl
  obtain ⟨g,⟨rg,_,gs⟩,pg⟩ := h.one 8 10 rfl
  obtain ⟨z,⟨rz,_,zs⟩,pz⟩ := h.one 9 11 rfl
  obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 10 12 rfl
  obtain ⟨b,⟨rb,_,bs⟩,pb⟩ := h.one 11 13 rfl
  obtain ⟨d,⟨_,_,ds⟩,pd⟩ := h.one 13 16 rfl
  refine ⟨⟨b,prod,g,pb.primitive_call,pp,ps.2.1,bs.2.2.2.2.1.trans rp,pg,gs.2.2.2.2.1,
    bs.2.2.2.2.2.1.trans rg,bs.2.2.1,?_⟩,?_⟩
  · have dp : d.arg 0 = (a.arg 1).get 0 := ds.1
    have db : d.arg 3 = b.out := ds.2.2.1.trans rb
    have dv : d.arg 4 = (a.arg 6).get 5 := ds.2.2.2.1
    rw [← dp,← db,← dv]
    exact plain_entry pd
  · have eq : z.arg 2 = ((a.arg 6).get 4).get 0 := zs.2.1
    unfold Monomial
    rw [← eq]
    exact ⟨_,HayateRustChecks.terminal pz pc.primitive_call (cs.1.trans rz)⟩

def StageResults (model : Model α) (p proof : Value α) :=
  Product model (proof.get 4) ∧ Accumulator model (proof.get 6) ∧
  Monomial model (proof.get 7) ∧ ∃ b, Deferred model (p.get 0) b (proof.get 8)

theorem MainStages.effects {p proof : Value α} (stages : MainStages m p proof) :
    StageResults m p proof := by
  obtain ⟨b,h,_,ac,mono,_,ph,eh,_,_,_,_,pa,_,ea,_,pm,em,_,_,opened⟩ := stages
  have hh := hadamard_check ph
  have ha := accumulator_check pa
  have hm := monomial_check pm
  rw [eh] at hh
  rw [ea] at ha
  rw [em] at hm
  exact ⟨hh,ha,hm,b.out,opened⟩

theorem SwitchingStages.effects {p proof : Value α} (stages : SwitchingStages m p proof) :
    Product m (proof.get 2) ∧ ∃ b, Deferred m (p.get 0) b (proof.get 5) := by
  obtain ⟨b,prod,_,_,pp,ep,_,_,_,_,_,opened⟩ := stages
  have h := product pp
  rw [ep] at h
  exact ⟨h,b.out,opened⟩


end FormalProof4FHE.HasteBoots.HayateRustDirect
