module
public import FormalProof4FHE.HasteBoots.WhirHonestWideJoint

@[expose] public section
/-! Read both table identities and every registered PBS relation from the same wire report. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamTruth
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirHonestOuterRun (raw)
open WhirHonestAdaptivePlan (value)
open WhirStatement (holds)
open WhirPbsRelation (Claim Registered circuit)
open WhirHonestWireIndex (changeCase)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
noncomputable section

def canonical (x : Claim) :=
  let _ := x.nz
  CanonicalPBS.Relation x.brBits x.ksBits x.stride x.shape x.key x.input x.output
    (CanonicalPBS.makeTrace x.brBits x.ksBits x.stride x.key x.input)

def valid (c : Case) (a : Parent) (o : Output c.k) :=
  holds c a o ∧ ∀ x : Claim, Registered (circuit c a) x →
    x.output = WhirPbsRelation.result x ∧ canonical x

def witnessed (c : Case) (w : World) :=
  ∃ a p o, value (raw c) w = some (a,p,o) ∧ valid c a o

variable (c : Case) (hl : 0 < c.gl) (hr : 0 < c.gr)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result c.k))
    (w : World) (a : Parent) (p : Wire c.k) (o : Output c.k)

theorem statement (report : WhirHonestFoldWire.Report c hl hr prog w a p o) :
    holds c a o := by
  let _ := c.nz
  obtain ⟨_,_,_,_,e,_,terminal,zero,gates,_,_,verified,_,_,_,_,_,left,right⟩ := report
  obtain ⟨_,_,_,_,l⟩ := left
  obtain ⟨_,_,_,_,r⟩ := right
  exact ⟨e.base,terminal,zero,gates,verified,l,r⟩

theorem universal (h : holds c a o) : valid c a o :=
  ⟨h, fun _ reg => ⟨WhirPbsRelation.output reg h, WhirPbsRelation.relation reg h⟩⟩

theorem wire (ok : value (raw c) w = some (a,p,o))
    (report : WhirHonestWireRelease.Output c hl hr prog w a p o) :
    witnessed c w :=
  ⟨a,p,o,ok,universal c a o (statement c hl hr prog w a p o report.1)⟩

theorem unique (h : witnessed c w) (hit : value (raw c) w = some (a,p,o)) : valid c a o := by
  obtain ⟨b,r,t,ok,good⟩ := h
  cases Option.some.inj (ok.symm.trans hit)
  exact good

include hl hr in
theorem restore (q : ℕ) (le : c.budget ≤ q) (yes : value (raw c) w ≠ none)
    (h : witnessed (changeCase q c) w) : witnessed c w := by
  obtain ⟨⟨b,r,t⟩,ok⟩ := Option.ne_none_iff_exists'.mp yes
  have good := unique (changeCase q c) w b r t h
    (WhirHonestWireIndex.accepted q c hl hr le w _ ok)
  exact ⟨b,r,t,ok,good⟩

theorem checked (h : witnessed c w)
    (hit : value (WhirStatement.verifier c) w = some (a,p,o)) : valid c a o := by
  unfold WhirStatement.verifier at hit
  dsimp only at hit
  split at hit
  · exact unique c w a p o h hit
  · exact ((Option.some_ne_none _) hit.symm).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamTruth
