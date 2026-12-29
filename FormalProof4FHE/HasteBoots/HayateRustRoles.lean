module
public import FormalProof4FHE.HasteBoots.HayateRustDirect

@[expose] public section
/-!
# The two proof roles in each verifier family

This file identifies the exact subproofs from the parent payload.
The public parameters and verifier setup are carried into the key
stage of the same call. Neither proof validity nor a stage schedule
is an input to these implications.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRoles

open HayateRustCalls HayateRustSource HayateRustEntry HayateRustChecks HayateRustOpening
  HayateRustDirect

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {α : Type} {m : Model α} {a : Call α}

def singleGate : Entry → Bool
  | .direct16 => true
  | _ => false

def version : Entry → String
  | .general17 => "snarks::packed_pbs::canonical::PROTOCOL_VERSION_GKR_PREFIX"
  | _ => "snarks::packed_pbs::canonical::PROTOCOL_VERSION_GKR_VIRTUAL"

def mainSlot : Entry → Nat
  | .general17 => 7
  | _ => 8

def keySlot : Entry → Nat
  | .general17 => 8
  | _ => 9

def keyId (single : Bool) := if single then key.id else keyBatch.id
def handoffId (single : Bool) := if single then handoff.id else handoffs.id

abbrev uniformMain := "snarks::packed_pbs::canonical::check_uniform_role0_context"
abbrev uniformKey :=
  "snarks::packed_key_switch::canonical::protocol::check_uniform_role2_context"
abbrev publicSetup := "snarks::packed_pbs::canonical::validate"

def Starts (model : Model α) (kind : Entry) (ps setup proof : Value α) :=
  proof.get 0 = model.named (version kind) ∧
  ∃ v u, model.primitive publicSetup v ∧ v.arg 0 = ps ∧ v.arg 1 = setup ∧
    model.primitive uniformMain u ∧ u.arg 0 = ps

theorem started (kind : Entry) (ok : Accepted m kind.inner a) :
    Starts m kind (a.arg 0) (a.arg 1) (a.arg 3) := by
  obtain ⟨_,h⟩ := ok.required
  cases kind <;> (
    obtain ⟨_,⟨_,eq,xs⟩,_⟩ := h.one 0 1 rfl
    obtain ⟨v,⟨_,_,vs⟩,pv⟩ := h.one 1 2 rfl
    obtain ⟨u,⟨_,_,us⟩,pu⟩ := h.one 2 3 rfl
    exact ⟨xs.1.symm.trans (Eq.trans eq xs.2.1),v,u,pv.primitive_call,
      vs.1,vs.2.1,pu.primitive_call,us.1⟩)

theorem handed (direct : Bool) (ok : Accepted m (handoffId direct) a) :
    ∃ c, Accepted m (keyId direct) c ∧ c.arg 1 = a.arg 1 ∧ c.arg 2 = a.arg 2 ∧
      c.arg 3 = a.arg 3 ∧ c.arg 4 = a.arg 4 ∧ c.arg 5 = a.arg 5 ∧ c.arg 6 = a.arg 6 := by
  obtain ⟨_,h⟩ := ok.required
  cases direct <;> (
    obtain ⟨v,⟨_,_,xs⟩,pv⟩ := h.one 0 1 rfl
    exact ⟨v,pv,xs.1,xs.2.1,xs.2.2.1,xs.2.2.2.1,xs.2.2.2.2.1,xs.2.2.2.2.2.1⟩)

def Handoff (model : Model α) (kind : Entry) (ps setup proof : Value α) :=
  ∃ c, Accepted model (keyId (singleGate kind)) c ∧
    c.arg 1 = ps.get 8 ∧ c.arg 2 = setup.get 2 ∧
    c.arg 6 = proof.get (keySlot kind) ∧
    c.arg 3 = proof.get 3

theorem switching (kind : Entry) (ok : Accepted m kind.inner a) :
    Handoff m kind (a.arg 0) (a.arg 1) (a.arg 3) := by
  obtain ⟨_,h⟩ := ok.required
  cases kind with
  | direct16 =>
    obtain ⟨x,⟨_,_,xs⟩,px⟩ := h.one 19 22 rfl
    obtain ⟨c,hc,cp,cs,acc,_,_,proof⟩ := handed true (m := m) (a := x) px
    exact ⟨c,hc,cp.trans xs.1,cs.trans xs.2.1,proof.trans xs.2.2.2.2.2.1,
      acc.trans xs.2.2.1⟩
  | batch =>
    obtain ⟨x,⟨_,_,xs⟩,px⟩ := h.one 12 15 rfl
    obtain ⟨c,hc,cp,cs,acc,_,_,proof⟩ := handed false (m := m) (a := x) px
    exact ⟨c,hc,cp.trans xs.1,cs.trans xs.2.1,proof.trans xs.2.2.2.2.2.1,acc.trans xs.2.2.1⟩
  | general17 =>
    obtain ⟨x,⟨_,_,xs⟩,px⟩ := h.one 15 20 rfl
    obtain ⟨c,hc,cp,cs,acc,_,_,proof⟩ := handed false (m := m) (a := x) px
    exact ⟨c,hc,cp.trans xs.1,cs.trans xs.2.1,proof.trans xs.2.2.2.2.2.1,acc.trans xs.2.2.1⟩

def Batched (model : Model α) (proof : Value α) :=
  Comparison model true (proof.get 1) ∧ Submitted model (proof.get 2)

def NeedsOpening (model : Model α) (ps proof : Value α) :=
  ∃ stages, Deferred model (ps.get 0) stages proof

theorem key_batch (ok : Accepted m keyBatch.id a) :
    Batched m ((a.arg 6).get 3) ∧ NeedsOpening m (a.arg 1) ((a.arg 6).get 5) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨g,⟨_,_,gs⟩,pg⟩ := h.one 9 12 rfl
  obtain ⟨d,⟨_,_,ds⟩,pd⟩ := h.one 12 15 rfl
  have proof : g.arg 4 = (a.arg 6).get 3 := gs.2.2.2.1
  have p : d.arg 0 = (a.arg 1).get 0 := ds.1
  have op : d.arg 4 = (a.arg 6).get 5 := ds.2.2.2.1
  constructor
  · rw [← proof]
    exact batch_check false pg
  · unfold NeedsOpening
    rw [← p,← op]
    exact ⟨_,plain_entry pd⟩

theorem fused_batch (ok : Accepted m fused.id a) :
    Batched m ((a.arg 3).get 5) ∧ NeedsOpening m (a.arg 0) ((a.arg 3).get 8) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨g,⟨_,_,gs⟩,pg⟩ := h.one 9 11 rfl
  have proof : g.arg 5 = (a.arg 3).get 5 := gs.2.2.2.2.1
  constructor
  · rw [← proof]
    exact batch_check true pg
  unfold NeedsOpening
  rcases h.either 11 13 14 rfl with plain | lift
  · obtain ⟨d,⟨_,_,ds⟩,pd⟩ := plain
    have p : d.arg 0 = (a.arg 0).get 0 := ds.1
    have op : d.arg 4 = (a.arg 3).get 8 := ds.2.2.2.1
    rw [← p,← op]
    exact ⟨_,plain_entry pd⟩
  · obtain ⟨d,⟨_,_,ds⟩,pd⟩ := lift
    have p : d.arg 0 = (a.arg 0).get 0 := ds.1
    have op : d.arg 5 = (a.arg 3).get 8 := ds.2.2.2.2.1
    rw [← p,← op]
    exact ⟨_,lift_entry pd⟩

theorem prefix_batch (ok : Accepted m prefixed.id a) :
    Batched m ((a.arg 3).get 5) ∧ Monomial m ((a.arg 3).get 6) ∧
    NeedsOpening m (a.arg 0) ((a.arg 3).get 7) := by
  obtain ⟨_,h⟩ := ok.required
  obtain ⟨g,⟨_,_,gs⟩,pg⟩ := h.one 9 12 rfl
  obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 10 13 rfl
  have proof : g.arg 5 = (a.arg 3).get 5 := gs.2.2.2.2.1
  have mono : c.arg 6 = (a.arg 3).get 6 := cs.2.2.2.2.2.1
  refine ⟨?_,?_,?_⟩
  · rw [← proof]
    exact batch_check true pg
  · rw [← mono]
    exact prefix_check pc
  unfold NeedsOpening
  rcases h.either 14 18 19 rfl with plain | lift
  · obtain ⟨d,⟨_,_,ds⟩,pd⟩ := plain
    have p : d.arg 0 = (a.arg 0).get 0 := ds.1
    have op : d.arg 4 = (a.arg 3).get 7 := ds.2.2.2.1
    rw [← p,← op]
    exact ⟨_,plain_entry pd⟩
  · obtain ⟨d,⟨_,_,ds⟩,pd⟩ := lift
    have p : d.arg 0 = (a.arg 0).get 0 := ds.1
    have op : d.arg 5 = (a.arg 3).get 7 := ds.2.2.2.2.1
    rw [← p,← op]
    exact ⟨_,lift_entry pd⟩


def Main (model : Model α) (kind : Entry) (ps setup proof : Value α) :=
  match kind with
  | .direct16 =>
    Slices model true ps setup (proof.get 5) (proof.get 8) ∧
    MainStages model ps proof ∧ StageResults model ps proof
  | .batch => Batched model (proof.get 5)
  | .general17 => Batched model (proof.get 5) ∧ Monomial model (proof.get 6)

def Key (model : Model α) (direct : Bool) (ps setup proof : Value α) :=
  if direct then
    Slices model false ps setup (proof.get 3) (proof.get 5) ∧
    SwitchingStages model ps proof ∧ Product model (proof.get 2) ∧ Monomial model (proof.get 4)
  else Batched model (proof.get 3)

theorem main (kind : Entry) (ok : Accepted m kind.inner a) :
    Main m kind (a.arg 0) (a.arg 1) (a.arg 3) ∧
    NeedsOpening m (a.arg 0) ((a.arg 3).get (mainSlot kind)) := by
  cases kind with
  | direct16 =>
    have hs := main_stages ok
    exact ⟨⟨main_slices ok,hs,hs.effects⟩,hs.effects.2.2.2⟩
  | batch => exact fused_batch ok
  | general17 =>
    obtain ⟨b,c,d⟩ := prefix_batch ok
    exact ⟨⟨b,c⟩,d⟩

theorem keys (direct : Bool) (ok : Accepted m (keyId direct) a) :
    (∃ c, m.primitive uniformKey c ∧ c.arg 0 = a.arg 1) ∧
    Key m direct (a.arg 1) (a.arg 2) (a.arg 6) ∧
    NeedsOpening m (a.arg 1) ((a.arg 6).get 5) := by
  constructor
  · obtain ⟨_,h⟩ := ok.required
    cases direct <;> (
      obtain ⟨c,⟨_,_,cs⟩,pc⟩ := h.one 0 1 rfl
      exact ⟨c,pc.primitive_call,cs.1⟩)
  cases direct
  · exact key_batch ok
  · obtain ⟨hs,term⟩ := key_stages ok
    exact ⟨⟨key_slices ok,hs,hs.effects.1,term⟩,hs.effects.2⟩

structure Roles (model : Model α) (kind : Entry) (ps setup proof : Value α) : Prop where
  starts : Starts model kind ps setup proof
  rotation : Main model kind ps setup proof
  openMain : NeedsOpening model ps (proof.get (mainSlot kind))
  handoff : Handoff model kind ps setup proof
  uniform : ∃ c, model.primitive uniformKey c ∧ c.arg 0 = ps.get 8
  switching : Key model (singleGate kind) (ps.get 8) (setup.get 2) (proof.get (keySlot kind))
  openKey : NeedsOpening model (ps.get 8) ((proof.get (keySlot kind)).get 5)

theorem roles (kind : Entry) (ok : Accepted m kind.inner a) :
    Roles m kind (a.arg 0) (a.arg 1) (a.arg 3) := by
  have ho := switching kind ok
  obtain ⟨c,hc,ep,es,ef,_⟩ := ho
  have same := keys (singleGate kind) hc
  rw [ep,es,ef] at same
  have rot := main kind ok
  exact ⟨started kind ok,rot.1,rot.2,switching kind ok,same.1,same.2.1,same.2.2⟩

open HayateRustDispatch (Configured)

structure Parameters (ps : Value α) : Prop where
  rotation : Configured true (ps.get 0)
  switching : Configured false ((ps.get 8).get 0)

def Both (model : Model α) (kind : Entry) (ps proof : Value α) :=
  ∃ mainStages switchStages,
    Checked model true (ps.get 0) mainStages (proof.get (mainSlot kind)) ∧
    Checked model false ((ps.get 8).get 0) switchStages ((proof.get (keySlot kind)).get 5)

theorem Roles.both {kind : Entry} {ps setup proof : Value α}
    (h : Roles m kind ps setup proof) (cfg : Parameters ps) : Both m kind ps proof := by
  obtain ⟨u,hu⟩ := h.openMain
  obtain ⟨v,hv⟩ := h.openKey
  exact ⟨u,v,hu.checked cfg.rotation,hv.checked cfg.switching⟩


end FormalProof4FHE.HasteBoots.HayateRustRoles
