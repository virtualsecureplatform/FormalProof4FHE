module
public import FormalProof4FHE.HasteBoots.WhirHonestPackageFields

@[expose] public section
/-! Characterize precisely which families of generated packages fit
a root-indexed registry. Stage payloads may depend on the full parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRootFamily
open NativeRootMessage (Digest)
open WhirAuxFork (Parent)
open WhirLookupRegistration (Setup)
open WhirStageReader (Spec Message Package resize)
open WhirRootRegistration (Registry packets root)
noncomputable section

def representative (d : Digest) : Parent :=
  ⟨[],by simp,0,0,0,d,d,d,d⟩

theorem section_root (d : Digest) : root (representative d) = d := rfl

def reindex {p q r t : ℕ} (cfg : Spec p r) (h : p = q) (e : p = t) :
    Message (resize cfg h) → Message (resize cfg e) := by
  subst q t
  exact id

theorem same {p q r : ℕ} (cfg : Spec p r) (h : p = q) (v : Message (resize cfg h)) :
    reindex cfg h h v = v := by
  subst q
  rfl

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}

def replace (base src : Package l z s t n m k) : Package l z s t n m k :=
  {base with
    left := {base.left with payload := reindex l src.leftWidth base.leftWidth src.left.payload}
    right := {base.right with payload := reindex z src.rightWidth base.rightWidth src.right.payload}}

theorem fixed (p : Package l z s t n m k) : replace p p = p := by
  unfold replace
  rw [same,same]

variable (family : Parent → Package l z s t n m k)

def Coherent := ∀ p q, root p = root q → replace (family p) (family q) = family q

def register : Registry l z s t n m k where
  template d := family (representative d)
  left p := reindex l (family p).leftWidth (family (representative (root p))).leftWidth
    (family p).left.payload
  right p := reindex z (family p).rightWidth (family (representative (root p))).rightWidth
    (family p).right.payload

theorem installed (ok : Coherent family) (p : Parent) :
    packets (register family) p = family p :=
  ok (representative (root p)) p rfl

theorem required (reg : Registry l z s t n m k) : Coherent (packets reg) := by
  intro p q eq
  change replace (reg.template (root p)) (packets reg q) = packets reg q
  rw [eq]
  exact fixed (packets reg q)

theorem criterion :
    (∃ reg : Registry l z s t n m k, packets reg = family) ↔ Coherent family := by
  constructor
  · rintro ⟨reg,rfl⟩
    exact required reg
  · exact fun ok => ⟨register family,funext (installed family ok)⟩

open InputIndexedOracle NativeTranscript
open WhirHonestLoop (Run)
open WhirHonestPackageSampler (Recipe Pair generate assemble)
open WhirOtp (Memory)

variable (a : Memory) (recipes : Parent → Recipe l z s t n m k)
    (outputs : ∀ p, Pair (recipes p))

def produced (p : Parent) := assemble a (recipes p) (outputs p)

theorem sampled (ok : Coherent (produced a recipes outputs)) (p : Parent)
    {pr : Digest} {fuel : ℕ} {w : World} {obs : List Observation}
    (run : Run w (WhirHonestStagePair.both pr fuel a (recipes p).br (recipes p).ks)
      (outputs p) obs) :
    Run w (generate pr fuel a (recipes p))
      (packets (register (produced a recipes outputs)) p) obs := by
  rw [installed _ ok p]
  exact (WhirHonestPackageSampler.exact_run _ _ _ _).mpr ⟨_,run,rfl⟩

theorem by_root (make : Digest → Package l z s t n m k) :
    Coherent (fun p => make (root p)) := by
  intro p q eq
  dsimp only
  rw [eq]
  exact fixed _

end
end FormalProof4FHE.HasteBoots.WhirHonestRootFamily
