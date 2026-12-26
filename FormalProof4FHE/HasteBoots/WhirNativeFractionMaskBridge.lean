module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskSelected

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskBridge

open WhirStageReader (Spec resize Message)
open WhirHonestStageSampler (Plan)
open WhirHonestStagePair (both)
open WhirHonestNativeMaskStage (Init)
open WhirHonestNativeVeilReader (setRow)
open WhirNativeFractionStageView (program props)
open WhirNativeFractionStageViewPair (sample viewed)
open WhirOtp (Memory)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
noncomputable section

open WhirFixedAssignment (Fixed)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestCompleteInstalled (selected)
open WhirNativeFractionMaskSelected (Observes)
open WhirHonestReaderTape (recorded)
open WhirStageExecution (Trace)
open WhirForkExecution (Check)
open WhirHonestReaderBranch (stage)

variable {n m p p' q q' : ℕ}
    {s : Spec p n} {t : Spec p' m} {h : p = q} {g : p' = q'}
    (x : Plan (resize s h)) (y : Plan (resize t g))
    (pr : Digest) (a : Memory) (w tape : World)

def programs (hs : p = 0) (ht : p' = 0) : Check (Trace n × Trace m) := by
  subst q
  subst q'
  subst p
  subst p'
  exact sample pr a x y

theorem bound (hs : p = 0) (ht : p' = 0) (fuel : ℕ) (e : fuel = 9) :
    props w (both pr 9 a (stage pr fuel tape s h x) (stage pr fuel tape t g y))
      (programs x y pr a hs ht) (Prod.map Message.out Message.out) := by
  subst q
  subst q'
  subst p
  subst p'
  subst fuel
  exact viewed pr a _ _ w

variable (u : Fixed) (j : Job u)


def before (hs : (fixed u j).base.pl = 0) (ht : (fixed u j).base.pk = 0) :=
  programs (plan u j).br (plan u j).ks u.base.d u.aux hs ht

theorem picked (hs : (fixed u j).base.pl = 0) (ht : (fixed u j).base.pk = 0) (budget : u.base.fuel = 9) :
    Observes u j w (before u j hs ht) :=
  bound (plan u j).br (plan u j).ks u.base.d u.aux w
    (recorded (fixed u j) (plan u j) w) hs ht u.base.fuel budget

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskBridge
