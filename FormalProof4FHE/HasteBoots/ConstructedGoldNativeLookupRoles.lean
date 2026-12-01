module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeDynamicLookupMembershipWork
@[expose] public section

/-! Every original native stage retains its actual source context, view and
registry slot. The literal parameter routing has only two helper classes;
this does not identify source parameters, original stages or root vectors. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles
open ClassicalGoldRoleBundle (Bundle Stage roleIndex)
open ConstructedGoldNativeLookupAllocation (helperTarget)
open ConstructedGoldNativeLookupViews (View)
open NativeRootMessage (Digest)
noncomputable section

def helperClass (stage : Stage) : Bool := decide (roleIndex stage = 0)

theorem helper_stage_eq (left right : Stage) (same : helperClass left = helperClass right) :
    ConstructedGoldNativeLookupContext.helperStage left = ConstructedGoldNativeLookupContext.helperStage right := by
  unfold helperClass at same
  unfold ConstructedGoldNativeLookupContext.helperStage
  split_ifs <;> simp_all

theorem helper_role_eq (left right : Stage) (same : helperClass left = helperClass right) :
    ConstructedGoldNativeLookupAllocation.helperRole left = ConstructedGoldNativeLookupAllocation.helperRole right := by
  unfold ConstructedGoldNativeLookupAllocation.helperRole
  rw [helper_stage_eq left right same]

theorem helper_parameters (bundle : Bundle) {profile : Digest} (left right : Stage) (same : helperClass left = helperClass right)
    (first last : View profile) (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) :
    (helperTarget bundle left first.roots first.template call).parameters =
      (helperTarget bundle right last.roots last.template call).parameters := by
  change ClassicalGoldRoleBundle.parameters bundle (ConstructedGoldNativeLookupContext.helperStage left) =
    ClassicalGoldRoleBundle.parameters bundle (ConstructedGoldNativeLookupContext.helperStage right)
  rw [helper_stage_eq left right same]

abbrev SourceIndex (bundle : Bundle) (profile : Digest) :=
  Σ stage : Stage, ConstructedGoldNativeLookupViews.SourceIndex bundle stage profile

def source (bundle : Bundle) (profile : Digest) (index : SourceIndex bundle profile) :=
  ConstructedGoldNativeLookupViews.source bundle index.1 profile index.2

def sourceOrigin (bundle : Bundle) (profile : Digest) (index : SourceIndex bundle profile) :
    CacheBackedCodeOrigin.Origin (source bundle profile index) :=
  ConstructedGoldNativeLookupViews.sourceOrigin bundle index.1 profile index.2

def sourceRole {bundle : Bundle} {profile : Digest} (index : SourceIndex bundle profile) :=
  ConstructedGoldNativeLookupAllocation.sourceRole index.1

theorem source_admitted (bundle : Bundle) (profile : Digest) :
    ∀ index : SourceIndex bundle profile, NativeGoldBatchCalibration.Matches (source bundle profile index) (sourceRole index) :=
  fun index => ConstructedGoldNativeLookupViews.source_admitted bundle index.1 profile index.2

theorem source_profiles (bundle : Bundle) (profile : Digest) :
    ∀ index : SourceIndex bundle profile, (source bundle profile index).parent.profile = profile :=
  fun index => ConstructedGoldNativeLookupViews.source_profiles bundle index.1 profile index.2

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupRoles
