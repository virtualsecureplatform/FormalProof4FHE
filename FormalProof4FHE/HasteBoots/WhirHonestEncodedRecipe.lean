module
public import FormalProof4FHE.HasteBoots.WhirHonestEncodedPackage

@[expose] public section
/-! Select the prover's source from the very same header as the reader.
Active lookup membership is checked on the selected rows. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEncodedRecipe
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestEncodedReader (Bank Uses)
open WhirStageReader (Spec Package resize)
open WhirLookupRegistration (Setup)
open WhirHonestStageSampler (Plan)
open WhirHonestPackageSampler (Recipe generate left right)
open WhirHonestPackageWriter (Choices)
open WhirHonestRegisteredPlan (Member)
open WhirHonestDeepFields (Fits)
open WhirHonestResolved (batch)
open WhirHonestLoop (Run)
open WhirOtp (Memory)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}

def select (b : Bank rl) (x : Plan l) : Plan l :=
  {x with src := {x.src with v := (b x.head).rows}}

theorem unchanged (b : Bank rl) (x : Plan l) (eq : (b x.head).rows = x.src.v) :
    select b x = x := by
  unfold select
  rw [eq]

structure Design (l : Spec pl rl) (z : Spec pk rr) (s t : Setup) (n m k : ℕ)
    (b : Bank rl) (d : Bank rr) where
  base : Package l z s t n m k
  br : Plan (resize l base.leftWidth)
  ks : Plan (resize z base.rightWidth)
  leftTail : Memory
  rightTail : Memory
  leftMember : Member base.left (b br.head).rows
  rightMember : Member base.right (d ks.head).rows
  flags : Choices s t

variable {b : Bank rl} {d : Bank rr} (x : Design l z s t n m k b d)

def recipe : Recipe l z s t n m k :=
  ⟨x.base,select b x.br,select d x.ks,x.leftTail,x.rightTail,x.leftMember,x.rightMember,x.flags⟩

theorem compatible (bl : Uses l b) (dr : Uses z d)
    {pr : Digest} {fuel : ℕ} {a : Memory} {w : World} {obs : List Observation}
    {pkg : Package l z s t n m k} (run : Run w (generate pr fuel a (recipe x)) pkg obs) :
    Fits (left (recipe x)).v (batch pr pkg.left) ∧ Fits (right (recipe x)).v (batch pr pkg.right) :=
  WhirHonestEncodedPackage.compatible pr fuel a (recipe x) b d bl dr rfl rfl run

end
end FormalProof4FHE.HasteBoots.WhirHonestEncodedRecipe
