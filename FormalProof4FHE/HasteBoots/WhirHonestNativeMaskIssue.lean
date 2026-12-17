module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMint

@[expose] public section
/-! Mine against the selected assignment before filling the submitted proof body. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskIssue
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
    (l : Layout) (h : Header) (v : ℕ → K)
local notation "A" => config u.base ref
local notation "V" => target A l u w j
local notation "X" => selected u w j
local notation "B" => br V (left X)
local notation "D" => ks V (right X)

def available := WhirHonestCompleteMine.Ready A l (compiled V) h u.aux B D w

def proof : Option (Wire u.base.k) :=
  WhirHonestNativeMaskMint.proof (compiled V) ref l h u.aux B D v w

def answered (f : Wire u.base.k) :=
  Answer w (profile u.base) u.base.fuel (parent u j w A l) (attach w u j A l f)
    (installedStage w u j A l)

set_option maxHeartbeats 850000 in
theorem issued (early : WhirHonestParent.Early l) (ready : available w u j ref l h)
    (f : Wire u.base.k) (gen : proof w u j ref l h v = some f) :
    answered w u (edit u h f j) ref l f := by
  have out := WhirHonestNativeMaskMint.verified (compiled V) ref l h u.aux B D v w early ready f gen
  have mult := WhirHonestNativeMaskMint.mult (compiled V) ref l h u.aux B D v w f gen
  have eq : attach w u (edit u h f j) A l f = f := by
    exact congrArg (fun m => {f with mult := m}) mult.symm
  unfold answered
  rw [eq]
  exact out
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskIssue
