module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyLedger
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSubmit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyReplaced
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompiledFields (br ks)
open WhirHonestPackageSampler (left right)
open WhirHonestLayout (Layout)
open WhirHonestHeader (Header)
open WhirHonestCompleteResponse (config)
open WhirHonestStreamProfile (profile)
open WhirHonestNativeMaskAccept (Answer)
open WhirHonestNativeMaskStart (attach)
open WhirHonestNativeMaskAtRoot (installedStage)
open WhirHonestNativeMaskCase (parent)
open WhirHonestNativeSelection (edit)
open WhirForkPath (Public)
open WhirForkVerifier (Wire)
open WhirGoldFour (K)
noncomputable section

variable (w : World) (u : Fixed) (j : Job u) (ref : Public u.base.n u.base.m u.base.k)
    (l : Layout) (h : Header)
local notation "A" => config u.base ref
local notation "V" => target A l u w j
local notation "X" => selected u w j
local notation "B" => br V (left X)
local notation "D" => ks V (right X)

open WhirHonestNativeMaskIssue (answered)
open WhirStageReader (stages)
open WhirRootRegistration (packets)
local notation "C" => compiled V
local notation "P" => WhirHonestHeader.finish A l w C h u.aux B D

/-- A replacement response can be checked independently of the mining procedure.
Only the two linear claims come from the previously installed lookup. -/
theorem replace (f : Wire u.base.k)
    (mult : f.mult = (WhirHonestCompiled.spec C P).claims)
    (out : Answer w (profile (C)) (C).fuel P f
      (stages (C).l (C).z (packets (C).reg))) :
    answered w u (edit u h f j) ref l f := by
  have eq : attach w u (edit u h f j) A l f = f := by
    exact congrArg (fun m => {f with mult := m}) mult.symm
  unfold answered
  rw [eq]
  exact out
end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyReplaced
