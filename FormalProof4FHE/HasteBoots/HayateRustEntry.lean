module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Library

@[expose] public section
/-!
# Accepted calls at the four typed Rust entry points

All arguments come from the projected caller. In particular a successful
wired invocation uses the resolver's returned vector, the same public
setup, and the V17 component of the same proof. The theorem is independent
of the decoder that produced the proof object.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustEntry

open HayateRustCalls HayateRustSource

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {α : Type} {m : Model α} {a : Call α}

abbrev Accepted (model : Model α) (id : Nat) (call : Call α) :=
  Returns library model (.body id) call

abbrev resolver :=
  "snarks::packed_pbs::canonical::classical::wiring::validate_and_resolve_wired_statements"

theorem resolved (ok : Accepted m wired.id a) :
    ∃ resolve inner : Call α,
      m.primitive resolver resolve ∧
      resolve.arg 0 = a.arg 2 ∧
      resolve.arg 1 = (a.arg 3).get 0 ∧
      resolve.arg 2 = (((a.arg 1).get 2).get 0).get 1 ∧
      Accepted m v17.id inner ∧
      inner.arg 0 = a.arg 0 ∧ inner.arg 1 = a.arg 1 ∧
      inner.arg 2 = resolve.out ∧ inner.arg 3 = (a.arg 3).get 1 := by
  obtain ⟨r,h⟩ := ok.required
  obtain ⟨x,⟨hx,_,args⟩,pass⟩ := h.one 0 1 rfl
  obtain ⟨y,⟨_,_,ys⟩,inner⟩ := h.one 1 2 rfl
  exact ⟨x,y,pass.primitive_call,args.1,args.2.1,args.2.2.1,inner,
    ys.1,ys.2.1,Eq.trans ys.2.2.1 hx,ys.2.2.2.1⟩


abbrev nandStatements := "snarks::packed_pbs::canonical::nand::nand_statements"
abbrev fromNand := "snarks::packed_pbs::canonical::impl::from_nand"

theorem converted (ok : Accepted m v17.id a) :
    ∃ collect inner : Call α,
      m.primitive nandStatements collect ∧
      collect.arg 0 = ((a.arg 1).get 2).get 0 ∧
      collect.arg 1 = a.arg 2 ∧ collect.arg 2 = m.named fromNand ∧
      Accepted m general.id inner ∧
      inner.arg 0 = a.arg 0 ∧ inner.arg 1 = a.arg 1 ∧
      inner.arg 2 = collect.out ∧ inner.arg 3 = a.arg 3 := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨x,⟨hx,_,args⟩,pass⟩ := h.one 0 1 rfl
  obtain ⟨y,⟨_,_,ys⟩,inner⟩ := h.one 1 2 rfl
  exact ⟨x,y,pass.primitive_call,args.1,args.2.1,args.2.2.1,inner,ys.1,ys.2.1,Eq.trans ys.2.2.1 hx,ys.2.2.2.1⟩

inductive Entry where
  | direct16
  | batch
  | general17

def Entry.outer : Entry → Nat
  | .direct16 => v16.id
  | .batch => batch16.id
  | .general17 => general.id

def Entry.inner : Entry → Nat
  | .direct16 => direct.id
  | .batch => fused.id
  | .general17 => prefixed.id

abbrev getter := "pcs::classical_profile::impl::profile"
abbrev profileId := "pcs::classical_profile::impl::id"
abbrev suite := "pcs::utils::hash::impl::SUITE_ID"
abbrev param := "snarks::packed_pbs::canonical::classical::parameters"

def Applied (model : Model α) (name : String) (input output : Value α) :=
  ∃ c : Call α, model.primitive name c ∧ c.arg 0 = input ∧ c.out = output

def OnProfile (model : Model α) (bundle : Value α) (method : String) (output : Value α) :=
  ∃ p, Applied model getter bundle p ∧ Applied model method p output

structure Profile (model : Model α) (bundle setup proof : Value α) : Prop where
  validField : ∃ x, OnProfile model bundle "pcs::classical_profile::impl::validate_field" x
  setupId : OnProfile model bundle profileId (setup.get 0)
  proofId : proof.get 0 = setup.get 0
  suiteId : setup.get 1 = model.named suite
  parent : ∃ x, OnProfile model bundle "pcs::classical_profile::impl::parent_transcript" x
  appends : ∃ c, model.primitive "helper::transcript::impl::append_message" c ∧
    c.arg 1 = .bytes [72,97,115,116,101,66,111,111,116,115,32,109,101,114,107,108,101,
      32,104,97,115,104,32,115,117,105,116,101,32,118,49] ∧ c.arg 2 = model.named suite

structure Enters (model : Model α) (kind : Entry)
    (bundle setup statements proof : Value α) (c : Call α) : Prop where
  profile : Profile model bundle setup proof
  parameters : Applied model param bundle (c.arg 0)
  setupArg : c.arg 1 = setup.get 2
  statementsArg : c.arg 2 = statements
  payloadArg : c.arg 3 = proof.get 1
  accepted : Accepted model kind.inner c

theorem enters (kind : Entry) (ok : Accepted m kind.outer a) :
    ∃ c, Enters m kind (a.arg 0) (a.arg 1) (a.arg 2) (a.arg 3) c := by
  obtain ⟨r,h⟩ := ok.required
  cases kind <;> (
    obtain ⟨p₁,⟨r₁,_,a₁⟩,c₁⟩ := h.one 0 1 rfl
    obtain ⟨p₂,⟨_,_,a₂⟩,c₂⟩ := h.one 1 2 rfl
    obtain ⟨p₃,⟨r₃,_,a₃⟩,c₃⟩ := h.one 2 3 rfl
    obtain ⟨p₄,⟨r₄,_,a₄⟩,c₄⟩ := h.one 3 4 rfl
    obtain ⟨p₅,⟨_,e₅,a₅⟩,_⟩ := h.one 4 5 rfl
    obtain ⟨p₆,⟨_,e₆,a₆⟩,_⟩ := h.one 5 6 rfl
    obtain ⟨p₇,⟨_,e₇,a₇⟩,_⟩ := h.one 6 7 rfl
    obtain ⟨p₈,⟨r₈,_,a₈⟩,c₈⟩ := h.one 7 8 rfl
    obtain ⟨p₉,⟨_,_,a₉⟩,c₉⟩ := h.one 8 9 rfl
    obtain ⟨app,⟨_,_,msg⟩,sent⟩ := h.one 9 10 rfl
    obtain ⟨p,⟨rp,_,ap⟩,cp⟩ := h.one 10 11 rfl
    obtain ⟨b,⟨_,_,args⟩,child⟩ := h.one 11 12 rfl
    have setup : r 4 = (a.arg 1).get 0 := a₅.1.symm.trans (Eq.trans e₅ a₅.2.1)
    have proof : r 4 = (a.arg 3).get 0 := a₆.1.symm.trans (Eq.trans e₆ a₆.2.1)
    refine ⟨b,⟨?_,?_,?_,?_,?_,?_⟩,
      ⟨p,cp.primitive_call,ap.1,Eq.trans (Eq.symm rp) args.1.symm⟩,args.2.1,
      args.2.2.1,args.2.2.2.1,child⟩
    · exact ⟨p₂.out,p₁.out,⟨p₁,c₁.primitive_call,a₁.1,rfl⟩,
        p₂,c₂.primitive_call,Eq.trans a₂.1 r₁,rfl⟩
    · exact ⟨p₃.out,⟨p₃,c₃.primitive_call,a₃.1,rfl⟩,p₄,c₄.primitive_call,
        Eq.trans a₄.1 r₃,Eq.trans (Eq.symm r₄) setup⟩
    · exact proof.symm.trans setup
    · exact a₇.1.symm.trans (Eq.trans e₇ a₇.2.1)
    · exact ⟨p₉.out,p₈.out,⟨p₈,c₈.primitive_call,a₈.1,rfl⟩,
        p₉,c₉.primitive_call,Eq.trans a₉.1 r₈,rfl⟩
    · exact ⟨app,sent.primitive_call,msg.1,msg.2.1⟩)


end FormalProof4FHE.HasteBoots.HayateRustEntry
