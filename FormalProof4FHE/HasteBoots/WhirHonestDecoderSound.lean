module
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderPublic

@[expose] public section
/-! Protocol 13 decoder in the direct and checked adaptive submission games. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDecoderSound
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestDecoderPublic (Plan parse bound)
open WhirHonestStreamProfile (profile)
open WhirHonestParentSubmission (Submission)
open OracleProgram (Program)
noncomputable section

variable (p : Plan)

theorem direct (q : Program (Submission (profile p.base))) (size : p.base.n ≤ 2^94) :
    law (WhirHonestParentSubmission.forged (profile p.base) (parse p) p.base.fuel q) ≤
      1 / 2^80 :=
  WhirHonestParentSubmission.sound _ _ _ q size

def verify := WhirHonestParentChecked.verify (profile p.base) (parse p) p.base.fuel

theorem sound {X : Type} (q : Program X) (route : X → WhirHonestStreamDesign.Request)
    (size : p.base.n ≤ 2^94) :
    law (WhirHonestParentChecked.forged (profile p.base) (parse p) p.base.fuel q route) ≤
      1 / 2^80 :=
  WhirHonestParentChecked.sound _ _ _ q route size

theorem binding (s : WhirHonestStreamDesign.Request) (w : World)
    (ok : WhirHonestParentChecked.accepted (profile p.base) (parse p) p.base.fuel s w) :
    ∃ a v t, WhirHonestAdaptivePlan.value
        (WhirHonestParentChecked.initial (profile p.base) p.base.fuel s) w = some (a,v) ∧
      bound p a t ∧ s.table.design.claim = WhirHonestDecoderClaim.claim p.params t := by
  obtain ⟨a,v,e,ha,he,hc,_⟩ :=
    WhirHonestParentChecked.decodeAccepted _ _ _ _ _ ok
  obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨b,t,hb,good,eq,_⟩ := WhirHonestDecoderPublic.origin _ _ _ hy
  cases WhirAuxFork.injective p.base.d hb
  split at h
  · cases Option.some.inj h
    exact ⟨_,v,t,ha,good,hc.symm.trans eq⟩
  · contradiction

end
end FormalProof4FHE.HasteBoots.WhirHonestDecoderSound
