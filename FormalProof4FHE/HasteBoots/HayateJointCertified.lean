module
public import FormalProof4FHE.HasteBoots.HayateJointTransition

@[expose] public section
/-! On missing extraction, the proof and its exact verifier transcript
give a play charged by the joint quantum experiment. The variable
holding the child XOF input belongs to the verifier's recorded queries. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

namespace Verifier

namespace Packet
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {b : Registry} {names : Names} {s : Cursor}
    (pf : Packet i tail) (src : Source Response (.step l tail))
    (enc : (Route.step l tail).Format Goldilocks) (api : Backend) (f : Feed)

theorem opening (h : Report b api.hash names (pf.run src enc api f s))
    (wrong : ∀ z, points src api f s = some z →
      ¬success liveRoots a i (pf.layout.source i b.cache) (weights i pf.point)
        pf.targets z pf.answers) :
    Certified b api.hash f names (pf.style api.hash) s (inner b (standard a) src (pf.claim b)) := by
  rw [run] at h
  rw [inner]
  refine Certified.draw h ?_
  intro z hz pass
  refine Certified.send pf.answers trivial ?_
  have checked := Certified.draw (b := b) (f := f) (style := pf.style api.hash)
    (r := ((standard a).draw pf.width).one)
    (one := one_draw pf.width (standard a).cap)
    (c := fun mix => routeCode b src.coin (.step l tail) src.steps
      (state liveRoots a i (pf.layout.source i b.cache,pf.point,pf.targets) z pf.answers mix) 0)
    pass (fun mix _ => pf.transition_ok src enc api f z mix)
  exact ⟨checked.1,Follows.failure (wrong z hz) checked.2⟩

def parsed (parse : Parse) :=
  parse pf.key = some ⟨pf.width.val+1,pf.layout⟩

theorem choice {parse : Parse} (role : Bool) (key : pf.parsed parse)
    (h : Report b api.hash names (pf.verify src enc api f b.rest role))
    (missing : ¬pf.found src api f role b) :
    b.has (setupInput role (b.rest role)) ∧
    Follows b f.first names (pf.style api.hash) (b.seed role) 0
      (selectedCode parse b (standard a) src) := by
  have checked := pf.opening src enc api f (s := pf.start api.hash b.rest role) h
    (fun z hz ok => missing ⟨z,hz,ok⟩)
  have backed : Backed b api.hash names (pf.baseCursor api.hash b.rest role) :=
    (Backed.feed (xs := header (i := i) (api.hash pf.key) pf.point pf.targets) checked.1).1
  obtain ⟨seen,eq⟩ := backed.1 (setupInput role (b.rest role)) List.mem_cons_self
  obtain ⟨seen',eq'⟩ := backed.1 pf.key (List.mem_cons_of_mem _ List.mem_cons_self)
  have seed : registered parse b (api.hash pf.key) pf.layout :=
    ⟨pf.key,seen'.trans (congrArg some eq'),key⟩
  have cert : Certified b api.hash f names (pf.style api.hash) (pf.baseCursor api.hash b.rest role)
      (selectedCode parse b (standard a) src) :=
    Certified.send (pf.claim b) ⟨pf.layout,seed,rfl⟩ checked
  refine ⟨seen,?_⟩
  rw [Registry.seed,eq]
  exact cert.2

end Packet

theorem charge {a : Setup} {b : Registry} {f : Coins} {names : Names} {style : Metadata}
    {parse : Parse} {role : Bool}
    (seeded : b.has (setupInput role (b.rest role)))
    (h : Follows b f names style (b.seed role) 0 (codec parse b (standard a) role)) :
    ReplayJoint.charged parse a b f names := by
  obtain ⟨play,win,next⟩ := h
  let w : ReplayJoint.Proof a := (style,⟨role,play⟩)
  have info : ∀ j t, ReplayJoint.atIndex parse b f w j = some t →
      (ReplayJoint.labels parse b a).valid w t ∧ Label names j ((ReplayJoint.labels parse b a).name w t) := by
    intro j t loc
    unfold ReplayJoint.atIndex ReplayJoint.Program program at loc
    rw [Dialogue.locate] at loc
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp loc
    obtain ⟨ok,rest,name⟩ := next j u hu
    rw [Nat.zero_add] at name
    have recorded := Visited.recorded (xs := []) (role := role) (b := b) (.start seeded) rest
    exact ⟨⟨ok,recorded⟩,name⟩
  exact ⟨w,win,fun i _ t loc => (info i t loc).1,fun i t loc => (info i t loc).2 i.isLt⟩

end Verifier

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
