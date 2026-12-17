module
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderClaim

@[expose] public section
/-! Specialize the public registry at the decoded parent and check allocation locally. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDecoderCase
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirPbsCase (Request build)
open WhirRootRegistration (root)
open WhirPbsRelation (Claim)
open WhirPbsCompiler (Layout compile)
open WhirPbsPlacement (Fits Available)
open WhirHonestParentRegistry (compiled)
open WhirHonestParentReplay (agrees)
open WhirHonestStreamProfile (profile)
noncomputable section

def freeze (c : Case) (a : Parent) : Case :=
  { c with reg := ⟨fun _ => c.reg.template (root a),fun _ => c.reg.left a,
      fun _ => c.reg.right a⟩ }

variable (c : Case) (a : Parent) (x : Claim) (l : Layout c.m x.n)

def room := Fits (c.reg.template (root a)) x l
def free := Available (c.reg.template (root a)).job (compile x l)

instance : Decidable (room c a x l) := by unfold room Fits; infer_instance
instance : Decidable (free c a x l) := by
  unfold free Available Function.Injective
  infer_instance

def make (h : room c a x l) (g : free c a x l) : Request :=
  ⟨freeze c a,x,fun _ => l,fun _ => h,fun _ => g⟩

def install : Option Request :=
  if ok : room c a x l ∧ free c a x l then some (make c a x l ok.1 ok.2) else none

theorem installed (h : room c a x l) (g : free c a x l) :
    install c a x l = some (make c a x l h g) :=
  dite_eq_left ⟨h,g⟩

theorem source (y : Request) (hit : install c a x l = some y) :
    ∃ h g, y = make c a x l h g := by
  unfold install at hit
  split at hit
  · exact ⟨_,_,(Option.some.inj hit).symm⟩
  · cases hit

def specialize (y : Request) (b : Parent) :=
  make y.base b y.claim (y.layout (root b)) (y.room _) (y.free _)

theorem shape (h : room c a x l) (g : free c a x l) :
    profile (build (make c a x l h g)) = profile c := by
  exact Eq.refl (⟨c.br,c.ks,c.index,c.n,c.m,c.k,c.nz,c.pow18,c.d,c.ctx⟩ :
    WhirHonestStreamProfile.Profile)

end
end FormalProof4FHE.HasteBoots.WhirHonestDecoderCase
