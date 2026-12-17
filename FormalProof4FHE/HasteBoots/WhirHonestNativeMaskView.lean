module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStage
public import FormalProof4FHE.HasteBoots.WhirHonestNativeTaped
import all FormalProof4FHE.HasteBoots.WhirHonestReaderTape

@[expose] public section
/-! Expose exactly the two reader specifications and messages used by the wire verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskView
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeMaskStage (Init)
open WhirHonestNativeVeilReader (setRow copy)
open WhirHonestStageRegistry (Ready entry payloads)
open WhirHonestPackageSampler (Recipe generate assemble)
open WhirHonestWorldReader (reader)
open WhirHonestReaderBranch (message)
open WhirStageReader (Spec Message Package resize)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
noncomputable section

structure Side (r : ℕ) where
  dim : ℕ
  cfg : Spec dim r
  msg : Message cfg

variable {r : ℕ} (s : Side r) (pr : Digest) (fuel : ℕ) (t : World) (f g : Init)
def set : Side r := ⟨_,setRow s.cfg f,copy s.cfg f s.msg⟩
def read : Side r := ⟨_,reader s.cfg pr fuel t,message pr fuel t s.cfg rfl s.msg⟩

theorem commute : read (set s f) pr fuel t = set (read s pr fuel t) f := rfl

variable {br ks : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (a : Memory) (w : World) (p : Package l z br ks n m k)

def view : Side rl × Side rr :=
  (⟨_,resize l p.leftWidth,p.left.payload⟩,⟨_,resize z p.rightWidth,p.right.payload⟩)

def observe (pair : Side rl × Side rr) :=
  (read pair.1 pr fuel t,read pair.2 pr fuel t)

def change (pair : Side rl × Side rr) := (set pair.1 f,set pair.2 g)

theorem observed (pair : Side rl × Side rr) :
    observe pr fuel t (change f g pair) = change f g (observe pr fuel t pair) := rfl

theorem generated (u : Recipe l z br ks n m k) (out : WhirHonestPackageSampler.Pair u) :
    view (assemble a u out) =
      (⟨_,resize l u.base.leftWidth,out.1⟩,⟨_,resize z u.base.rightWidth,out.2⟩) := by
  have h := WhirHonestPackageWriter.payloads a (WhirHonestPackageSampler.fill u out)
    (WhirHonestPackageSampler.left u) (WhirHonestPackageSampler.right u) u.flags
  exact Prod.ext (congrArg (Side.mk _ _) h.1) (congrArg (Side.mk _ _) h.2)

private theorem resized {p q : ℕ} (cfg : Spec p r) (h : p = q) (msg : Message (resize cfg h)) :
    (⟨_,resize (reader cfg pr fuel t) h,message pr fuel t cfg h msg⟩ : Side r) =
      read ⟨_,resize cfg h,msg⟩ pr fuel t := by
  subst q
  rfl

variable (u : Fixed) (x : InputPlan u)
local notation "T" => WhirHonestReaderTape.recorded u x w
local notation "Y" => WhirHonestReaderFixed.recipe T u x
local notation "E" => entry u.base.d u.base.fuel u.aux

theorem replay (h : Ready u.base.d u.base.fuel u.aux w x) :
    view (E T Y) = observe u.base.d u.base.fuel T (view (E w x)) := by
  obtain ⟨obs,run⟩ := (WhirHonestStageRegistry.exact_entry _ _ _ _ _).mpr h
  obtain ⟨out,live,eq⟩ := (WhirHonestPackageSampler.exact_run _ _ _ _).mp run
  have moved := WhirHonestReaderTape.transport u x w T out obs live
  have hit : WhirGroundQueries.answer (WhirHonestStagePair.both u.base.d u.base.fuel u.aux
      (Y).br (Y).ks) w = some
      (message u.base.d u.base.fuel T u.base.l _ out.1,
       message u.base.d u.base.fuel T u.base.z _ out.2) := congrArg Prod.fst moved
  rw [eq,generated]
  unfold entry
  rw [← (WhirHonestReaderTape.messages u x w h).2,generated]
  unfold payloads
  rw [hit]
  exact Prod.ext (resized _ _ _ _ _ _) (resized _ _ _ _ _ _)
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskView
