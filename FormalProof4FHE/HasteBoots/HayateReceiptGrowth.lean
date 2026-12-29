module
public import FormalProof4FHE.HasteBoots.HayateLoggedReader

@[expose] public section
/-!
# Retention of positive digest receipts

Adding earlier setup records does not invalidate any of the
ordered, direct or stacked checks on a proof page.
-/
namespace FormalProof4FHE.HasteBoots.HayateReceiptGrowth

open WhirMultiProof (Cache)
open WhirCacheAgreement (Extends)
open HayateDigestLog (logged)
open HayateLocations (Version)
open HayateParameterLog (Parameters)
open HayateLookupRequests (Spec)
open HayateLookupManifest (Covers)
open HayateLookupLog (Auth Guard)
open HayateLookupRead (Manifest)
open HayateLoggedReader (Primary Secondary main key)
open HayateHistory (Page)
open HayateCircuit (Claim)
open HayateProfiles (Tape)
open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 17500

variable {old final : Cache} (le : Extends old final)
    {p : Parameters} {v : Version} {k e s j : ℕ} {small : k ≤ 1024}
    {z : Page} {c : Claim k} {l : List Tape}
    {helper : Input} {matrix : Digest} {vars n off : ℕ}
include le

theorem receipt {m : Manifest s}
    (h : Auth (logged old) v k helper matrix vars m) :
    Auth (logged final) v k helper matrix vars m := by
  unfold Auth at h ⊢
  split at h <;> rename_i eq
  · rw [ite_eq_left eq]
    exact le _ _ h
  rw [ite_eq_right eq]
  exact ⟨le _ _ h.helper,le _ _ h.source,fun i => le _ _ (h.slot i)⟩

theorem guard {spec : Fin j → Spec s} {pos : 0 < s} {cover : Covers spec}
    (h : Guard (logged old) v k helper matrix vars n off pos cover z) :
    Guard (logged final) v k helper matrix vars n off pos cover z :=
  fun m eq => receipt le (h m eq)

theorem rotation {a : Primary v k} (h : main small p e a old c z l) :
    main small p e a final c z l := by
  obtain ⟨data,read,⟨inner,outer,⟨params,lookup⟩,ctx⟩,order⟩ := h
  exact ⟨data,read,⟨inner,outer,⟨⟨le _ _ params.matrix,le _ _ params.inner,
    le _ _ params.outer⟩,guard le lookup⟩,ctx⟩,order⟩

theorem switching {a : Secondary k} (h : key small v p e a old c z l) :
    key small v p e a final c z l := by
  obtain ⟨data,read,⟨ctx,⟨params,lookup⟩,eq⟩,order⟩ := h
  exact ⟨data,read,⟨ctx,⟨⟨le _ _ params.matrix,le _ _ params.inner⟩,guard le lookup⟩,eq⟩,
    order⟩

end
end FormalProof4FHE.HasteBoots.HayateReceiptGrowth
