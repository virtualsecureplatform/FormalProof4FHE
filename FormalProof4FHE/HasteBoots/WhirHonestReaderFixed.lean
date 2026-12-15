module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderBranch

@[expose] public section
/-! Reconfigure the readers on every registry entry while keeping
the original jobs, parent-dependent messages and wiring. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderFixed
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirStageReader (Spec Package)
open WhirRootRegistration (Registry)
open WhirLookupRegistration (Setup)
open WhirFixedAssignment (Fixed)
open WhirHonestWorldReader (reader configured)
open WhirHonestReaderBranch (message branch stage member same failure)
open WhirHonestPackageRun (InputPlan)
open WhirHonestPackageSampler (left right)
open WhirHonestStageRegistry (Ready)
noncomputable section

variable (pr : Digest) (fuel : ℕ) (w : World) {pl pk rl rr n m k : ℕ}
    {l : Spec pl rl} {z : Spec pk rr} {s t : Setup}

def pkg (p : Package l z s t n m k) :
    Package (reader l pr fuel w) (reader z pr fuel w) s t n m k :=
  ⟨p.job,p.space,p.leftWidth,p.rightWidth,branch pr fuel w l p.leftWidth p.left,
    branch pr fuel w z p.rightWidth p.right⟩

def registry (reg : Registry l z s t n m k) :
    Registry (reader l pr fuel w) (reader z pr fuel w) s t n m k where
  template r := pkg pr fuel w (reg.template r)
  left a := message pr fuel w l _ (reg.left a)
  right a := message pr fuel w z _ (reg.right a)

variable (u : Fixed)

def fixed : Fixed where
  base := {u.base with
    l := reader u.base.l u.base.d u.base.fuel w
    z := reader u.base.z u.base.d u.base.fuel w
    reg := registry u.base.d u.base.fuel w u.base.reg}
  claim := u.claim
  aux := u.aux
  wiring := u.wiring
  room := u.room
  free := u.free

theorem readers : WhirHonestReaderPair.Setup (fixed w u) w :=
  ⟨configured _ _ _ _,configured _ _ _ _⟩

variable (x : InputPlan u)

def recipe : InputPlan (fixed w u) where
  base := pkg u.base.d u.base.fuel w x.base
  br := stage u.base.d u.base.fuel w u.base.l _ x.br
  ks := stage u.base.d u.base.fuel w u.base.z _ x.ks
  leftTail := x.leftTail
  rightTail := x.rightTail
  leftMember := member _ _ _ _ _ _ _ x.leftMember
  rightMember := member _ _ _ _ _ _ _ x.rightMember
  flags := x.flags

theorem plans : left (recipe w u x) = left x ∧ right (recipe w u x) = right x :=
  ⟨same u.base.d u.base.fuel w u.base.l _ _ _ x.leftMember _,
   same u.base.d u.base.fuel w u.base.z _ _ _ x.rightMember _⟩

theorem ready (world : World := w) : Ready u.base.d u.base.fuel u.aux world (recipe w u x) ↔
    Ready u.base.d u.base.fuel u.aux world x :=
  and_congr (not_congr (failure _ _ w u.base.l _ x.br _ _))
    (not_congr (failure _ _ w u.base.z _ x.ks _ _))

theorem sources (src : WhirHonestRegistryWriter.Sources u x) :
    WhirHonestRegistryWriter.Sources (fixed w u) (recipe w u x) := by
  obtain ⟨b,d,hb,hd,bs,ds⟩ := src
  refine ⟨b,d,WhirHonestEncodedReader.retained _ _ _ _ w hb,
    WhirHonestEncodedReader.retained _ _ _ _ w hd,?_,?_⟩
  · exact (congrArg (fun a => (b a).rows)
      (WhirHonestReaderBranch.head u.base.d u.base.fuel w u.base.l _ x.br)).trans
      (bs.trans (WhirHonestReaderBranch.values u.base.d u.base.fuel w u.base.l _ x.br).symm)
  · exact (congrArg (fun a => (d a).rows)
      (WhirHonestReaderBranch.head u.base.d u.base.fuel w u.base.z _ x.ks)).trans
      (ds.trans (WhirHonestReaderBranch.values u.base.d u.base.fuel w u.base.z _ x.ks).symm)

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderFixed
