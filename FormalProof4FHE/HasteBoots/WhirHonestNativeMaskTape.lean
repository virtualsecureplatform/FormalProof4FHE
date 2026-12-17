module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskView
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskStage
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedWire

@[expose] public section
/-! The sampler produces the same transcript and payloads when mask inputs are installed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTape
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeMaskStage (Init)
open WhirHonestNativeVeilReader (setRow copy)
open WhirHonestNativePairedWire (replaceRows)
open WhirHonestStageSampler (Plan)
open WhirHonestPackageSampler (Recipe generate assemble)
open WhirHonestStageRegistry (Ready entry)
open WhirHonestLoop (Run)
open WhirStageReader (Message Spec resize)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
noncomputable section

variable (pr : Digest) (fuel : ℕ) (a : Memory) (w : World) (f g : Init)

def changePlan {p r : ℕ} {cfg : Spec p r} (s : Plan cfg) : Plan (setRow cfg f) :=
  ⟨s.src,s.head,s.middle,s.suffix,s.size,s.width⟩

theorem branch {p r : ℕ} {cfg : Spec p r} (s : Plan cfg) (m : Message cfg)
    (obs : List Observation) (run : Run w (WhirHonestStageSampler.generate cfg pr fuel a s) m obs) :
    Run w (WhirHonestStageSampler.generate _ pr fuel a (changePlan f s)) (copy cfg f m) obs := by
  obtain ⟨eq,h⟩ := (WhirHonestStageSampler.exact_run _ pr fuel a s).mp run
  apply (WhirHonestStageSampler.exact_run _ pr fuel a _).mpr
  exact ⟨congrArg (copy cfg f) eq,h⟩

variable {br ks : Setup} {n m k pl pk : ℕ} {l : Spec pl 186} {z : Spec pk 25}
    (u : Recipe l z br ks n m k)
local notation "L" => resize l u.base.leftWidth
local notation "R" => resize z u.base.rightWidth

def install : Recipe (setRow L f) (setRow R g) br ks n m k where
  base := replaceRows u.base f g
  br := changePlan f u.br
  ks := changePlan g u.ks
  leftTail := u.leftTail
  rightTail := u.rightTail
  leftMember := u.leftMember
  rightMember := u.rightMember
  flags := u.flags

open WhirHonestNativeMaskView (view change generated)
theorem transport (out : WhirHonestPackageSampler.Pair u) (obs : List Observation)
    (run : Run w (WhirHonestStagePair.both pr fuel a u.br u.ks) out obs) :
    Run w (generate pr fuel a (install f g u))
      (assemble a (install f g u) (copy L f out.1,copy R g out.2)) obs := by
  obtain ⟨ls,rs,x,y,h⟩ := (WhirHonestStagePair.split _ _ _ _ _).mp run
  apply (WhirHonestPackageSampler.exact_run _ _ _ _).mpr
  refine ⟨(copy L f out.1,copy R g out.2),?_,rfl⟩
  exact (WhirHonestStagePair.split _ _ _ _ _).mpr
    ⟨ls,rs,branch pr fuel a w f u.br _ _ x,branch pr fuel a w g u.ks _ _ y,h⟩

theorem same (ready : Ready pr fuel a w u) :
    WhirPreludeTrace.events w (generate pr fuel a (install f g u)) =
      WhirPreludeTrace.events w (generate pr fuel a u) ∧
    view (entry pr fuel a w (install f g u)) = change f g (view (entry pr fuel a w u)) := by
  obtain ⟨obs,x⟩ := (WhirHonestStageRegistry.exact_entry _ _ _ _ _).mpr ready
  obtain ⟨out,h,eq⟩ := (WhirHonestPackageSampler.exact_run _ _ _ _).mp x
  have y := transport pr fuel a w f g u out obs h
  refine ⟨(congrArg Prod.snd y).trans (congrArg Prod.snd x).symm,?_⟩
  rw [WhirHonestStageRegistry.sampled _ _ _ _ _ y,eq,generated,generated]
  rfl

def seen := WhirHonestNativeMaskView.observe pr fuel
  (WhirPreludeCases.tape (WhirPreludeTrace.events w (generate pr fuel a u))) (view (entry pr fuel a w u))

theorem readback (ready : Ready pr fuel a w u) :
    seen pr fuel a w (install f g u) = change f g (seen pr fuel a w u) := by
  have h := same pr fuel a w f g u ready
  unfold seen
  rw [h.1,h.2,WhirHonestNativeMaskView.observed]
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTape
