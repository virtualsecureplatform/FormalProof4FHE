module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupMembershipWork
@[expose] public section

/-! All native caller roots/templates sharing one profile retain the same
constructed Gold source/helper parameter borrows. Actual roots, registry
order/aliases, proof, requests, tables, parent input and fuels may vary.
Every source context keeps its original retained constructor origin. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeLookupAllocation (helperTarget helperRole sourceRole)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
noncomputable section

structure View (profile : Digest) where
  roots : Vector Digest
  template : NativeGoldHelperVerification.Context (Vector Opening)
  profile_eq : template.parent.profile = profile

def context (bundle : Bundle) (stage : Stage) {profile : Digest} (view : View profile) :=
  ConstructedGoldNativeLookupContext.context bundle stage view.roots view.template

def allocation (bundle : Bundle) (stage : Stage) {profile : Digest} (view : View profile) :=
  ConstructedGoldNativeLookupAllocation.allocation bundle stage view.roots view.template

/-- The index includes each original root vector and every original slot,
including aliases and unused slots, across every caller template. -/
abbrev SourceIndex (bundle : Bundle) (stage : Stage) (profile : Digest) :=
  Σ view : View profile, Fin (context bundle stage view).registry.val.length

def source (bundle : Bundle) (stage : Stage) (profile : Digest) (index : SourceIndex bundle stage profile) :=
  RegistryPublicSource.context (context bundle stage index.1) index.2

def sourceOrigin (bundle : Bundle) (stage : Stage) (profile : Digest) (index : SourceIndex bundle stage profile) :
    CacheBackedCodeOrigin.Origin (source bundle stage profile index) :=
  let ctx := context bundle stage index.1
  let alloc := allocation bundle stage index.1
  RegistryPublicSource.origin ctx alloc.entries alloc.reachable alloc.references
    (AllocatedLookupContext.assemble_spec alloc.entries alloc.helperHandle alloc.references alloc.template ctx alloc.assembled).1 index.2

theorem source_admitted (bundle : Bundle) (stage : Stage) (profile : Digest) :
    ∀ index, NativeGoldBatchCalibration.Matches (source bundle stage profile index) (sourceRole stage) :=
  fun index => ConstructedGoldNativeLookupAllocation.source_admitted bundle stage index.1.roots index.1.template index.2

theorem source_profiles (bundle : Bundle) (stage : Stage) (profile : Digest) :
    ∀ index : SourceIndex bundle stage profile, (source bundle stage profile index).parent.profile = profile :=
  fun index => index.1.profile_eq

/-- Template changes preserve the original retained helper parameters; the
actual call data of both anchors remains present. -/
theorem helper_parameters (bundle : Bundle) (stage : Stage) {profile : Digest} (left right : View profile)
    (leftCall rightCall : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) :
    (helperTarget bundle stage left.roots left.template leftCall).parameters =
      (helperTarget bundle stage right.roots right.template rightCall).parameters := rfl

theorem helper_profile (bundle : Bundle) (stage : Stage) {profile : Digest} (view : View profile)
    (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) :
    (helperTarget bundle stage view.roots view.template call).transcript.profile = profile := view.profile_eq

def helperOrigin (bundle : Bundle) (stage : Stage) {profile : Digest} (view : View profile)
    (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) :
    CacheBackedSingleOpening.Origin (helperTarget bundle stage view.roots view.template call) :=
  let ctx := context bundle stage view
  let alloc := allocation bundle stage view
  AllocatedOpeningLifetimeBound.helperOrigin ctx alloc.entries alloc.reachable alloc.helperHandle alloc.references alloc.template alloc.assembled
    (helperTarget bundle stage view.roots view.template call) rfl

theorem helper_admitted (bundle : Bundle) (stage : Stage) {profile : Digest} (view : View profile)
    (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) :
    SingleOpeningCalibration.Matches (helperTarget bundle stage view.roots view.template call) (helperRole stage) :=
  ConstructedGoldNativeLookupAllocation.helper_admitted bundle stage view.roots view.template call

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupViews
