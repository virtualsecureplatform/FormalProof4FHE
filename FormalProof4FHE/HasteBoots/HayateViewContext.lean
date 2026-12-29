module
public import FormalProof4FHE.HasteBoots.HayateViewScan
public import FormalProof4FHE.HasteBoots.HayateLoggedReader
public import FormalProof4FHE.HasteBoots.HayateOpeningIndex

@[expose] public section
/-!
# Extracting plans from the context of the logged reader

The GKR and opening phases may have different pages. Read the jobs
on the first and recover the plan, the matrix context and the
normalized request on the second.
-/
namespace FormalProof4FHE.HasteBoots.HayateViewContext

open HayateLocations (Version count keyCount)
open HayateProfiles (Tape)
open HayateHistory (Page)
open HayatePayload (parent)
open HayateBundles (Tuple)
open HayateCircuit (Claim)
open HayateLoggedReader (Primary Secondary)
open HayateNativeReader (Rotation Switch)
open HayateReadPhases (mid middle)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateLookupRead (checked)
open HayateBranches (announced)
open HayateMultiplicity (Provided)
open HayateGeometryPlans (rotation switching)
open HayateParameterLog (Parameters)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 19000

variable {A : Type} {k n e start : ℕ} {v : Version} {small : k ≤ 1024}
    {z : Page} {l : List Tape} {c : Claim k} {f : Claim k → A} {db : Cache} {pr : Parameters}

def rotate (e start : ℕ) (small : k ≤ 1024) (f : Claim k → A) (a : Primary v k) :=
  HayateClaimRoles.rotate e start small f (HayateLoggedReader.rotate e a)

def switch (v : Version) (e start : ℕ) (small : k ≤ 1024) (f : Claim k → A) (a : Secondary k) :=
  HayateClaimRoles.switch e start small f (HayateLoggedReader.switch v e a)

theorem rotation_jobs {a : Primary v k} {u : Rotation (count v k) × A}
    (ctx : rotate e start small f a z l = some u)
    (t : HayateGkr.Data (Tuple (count v k)) 17 n)
    (sent : mid n 0 z u.1.lookup 0 = some (announced t 0)) :
    Provided (rotationPlan v k e) (parent z) 0 t.tasks := by
  obtain ⟨_,mapped,rfl⟩ := Option.map_eq_some_iff.mp ctx
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨m,eq,h,_⟩ := (middle 0 z _ 0 t).mp sent
  obtain ⟨_,rfl⟩ := (checked _ _ _ _ _ _ _ _ _).mp eq
  exact h

theorem switching_jobs {a : Secondary k} {u : Switch (keyCount k) × A}
    (ctx : switch v e start small f a z l = some u)
    (t : HayateGkr.Data (Tuple (keyCount k)) 12 n)
    (sent : mid n 1 z u.1.lookup 0 = some (announced t 0)) :
    Provided (switchingPlan v k e) (parent z) 1 t.tasks := by
  obtain ⟨_,mapped,rfl⟩ := Option.map_eq_some_iff.mp ctx
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨m,eq,h,_⟩ := (middle 1 z _ 0 t).mp sent
  obtain ⟨_,rfl⟩ := (checked _ _ _ _ _ _ _ _ _).mp eq
  exact h

theorem rotation_context {a : Primary v k} {u : Rotation (count v k) × A}
    (ctx : rotate e start small f a z l = some u)
    (guard : HayateLoggedReader.main small pr e a db c z l) :
    ∃ h : HayateRecordedNames.Main v k, HayateLoggedReader.mainOrder e l small h z ∧
      HayateGeometryPlans.Consistent v k (rotation v k small h.header) z ∧
      ∃ b : HayateSparseReader.Rotation (count v k), u.1 = b.decode k z ∧
        b.rows = rotation v k small h.header ∧ b.matrix = h.matrix := by
  obtain ⟨h,eq,_,order⟩ := guard
  obtain ⟨_,mapped,rfl⟩ := Option.map_eq_some_iff.mp ctx
  obtain ⟨_,geom,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨_,g,layout,_,rfl⟩ := (HayateGeometryReader.rotated ..).mp geom
  simp only [HayatePackedReader.project,HayateLoggedReader.rotate,eq,Option.map_some,
    Option.some.injEq] at g
  subst_vars
  exact ⟨h,order,layout,_,rfl,rfl,rfl⟩

theorem switching_context {a : Secondary k} {u : Switch (keyCount k) × A}
    (ctx : switch v e start small f a z l = some u)
    (guard : HayateLoggedReader.key small v pr e a db c z l) :
    ∃ h : HayateRecordedNames.Key k, HayateLoggedReader.keyOrder e l small v h z ∧
      ∃ b : HayateSparseReader.Switch (keyCount k), u.1 = b.decode k z ∧
        b.rows = switching k small h.header ∧ b.matrix = h.matrix := by
  obtain ⟨h,eq,_,order⟩ := guard
  obtain ⟨_,mapped,rfl⟩ := Option.map_eq_some_iff.mp ctx
  obtain ⟨_,geom,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨_,g,_,rfl⟩ := (HayateGeometryReader.switched ..).mp geom
  simp only [HayatePackedReader.project,HayateLoggedReader.switch,eq,Option.map_some,
    Option.some.injEq] at g
  subst_vars
  exact ⟨h,order,_,rfl,rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.HayateViewContext
