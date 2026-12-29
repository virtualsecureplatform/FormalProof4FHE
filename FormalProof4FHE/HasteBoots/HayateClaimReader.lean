module
public import FormalProof4FHE.HasteBoots.HayateReadSlots
public import FormalProof4FHE.HasteBoots.HayatePackedSingle

@[expose] public section
/-!
# What a successful context read fixes

Commitment headers may depend on the available page and earlier
challenges. The public claim fixes the product data at every draw.
The first middle draw also fixes the jobs from the public lookup
specification and the decoded multiplicities.
-/
namespace FormalProof4FHE.HasteBoots.HayateClaimReader

open HayateProfiles (Tape)
open HayateLocations (Version count keyCount)
open HayateHistory (Page)
open HayateCircuit (Claim)
open HayateBundles (Tuple)
open HayateGeometryReader (Main Key)
open HayateNativeReader (Context Rotation Switch)
open HayateSparseReader (fill fillKey)
open HayatePackedReader (fixed project constant)
open HayateReadPhases (mid middle)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateLookupRead (rotation switching checked)
open HayatePayload (parent)
open HayateBranches (announced)
open HayateMultiplicity (Provided)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

variable {A : Type} {k e start n : ℕ} {v : Version}
  {c : Claim k} {small : k ≤ 1024}
  {z : Page} {l : List Tape}

def main (e start : ℕ) (small : k ≤ 1024) (c : Claim k) (head : Context (Main v k))
    (f : Claim k → A) : Context (Rotation (count v k) × A) :=
  fill k (HayateRegistryReader.rotate v k e start
    (HayateGeometryReader.rotate e small (project (fun a b => (a,f b)) (fixed c head))))

def key (e start : ℕ) (small : k ≤ 1024) (c : Claim k) (head : Context (Key v k))
    (f : Claim k → A) : Context (Switch (keyCount k) × A) :=
  fillKey k (HayateRegistryReader.switch v k e start
    (HayateGeometryReader.switch e small (project (fun a b => (a,f b)) (fixed c head))))

theorem rotated {head : Context (Main v k)} {f : Claim k → A} {a : Rotation (count v k) × A}
    (ok : main e start small c head f z l = some a) :
    a.1.lookup = rotation v k e z (l.length-start) ∧ a.2 = f c := by
  obtain ⟨_,mapped,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨_,geometry,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨_,h,_,_,rfl⟩ := (HayateGeometryReader.rotated _ _ _ _ _).mp geometry
  obtain ⟨_,_,rfl⟩ := (constant _ _ _ _ _ _).mp h
  exact ⟨rfl,rfl⟩

theorem switched {head : Context (Key v k)} {f : Claim k → A} {a : Switch (keyCount k) × A}
    (ok : key e start small c head f z l = some a) :
    a.1.lookup = switching v k e z (l.length-start) ∧ a.2 = f c := by
  obtain ⟨_,mapped,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨_,geometry,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨_,h,_,rfl⟩ := (HayateGeometryReader.switched _ _ _ _ _).mp geometry
  obtain ⟨_,_,rfl⟩ := (constant _ _ _ _ _ _).mp h
  exact ⟨rfl,rfl⟩

theorem main_jobs {head : Context (Main v k)} {f : Claim k → A} {a : Rotation (count v k) × A}
    (ok : main e start small c head f z l = some a)
    (t : HayateGkr.Data (Tuple (count v k)) 17 n)
    (read : mid n 0 z a.1.lookup 0 = some (announced t 0)) :
    Provided (rotationPlan v k e) (parent z) 0 t.tasks := by
  rw [(rotated ok).1] at read
  obtain ⟨m,eq,h,_⟩ := (middle 0 z _ 0 t).mp read
  obtain ⟨_,rfl⟩ := (checked _ _ _ _ _ _ _ _ _).mp eq
  exact h

theorem key_jobs {head : Context (Key v k)} {f : Claim k → A} {a : Switch (keyCount k) × A}
    (ok : key e start small c head f z l = some a)
    (t : HayateGkr.Data (Tuple (keyCount k)) 12 n)
    (read : mid n 1 z a.1.lookup 0 = some (announced t 0)) :
    Provided (switchingPlan v k e) (parent z) 1 t.tasks := by
  rw [(switched ok).1] at read
  obtain ⟨m,eq,h,_⟩ := (middle 1 z _ 0 t).mp read
  obtain ⟨_,rfl⟩ := (checked _ _ _ _ _ _ _ _ _).mp eq
  exact h

end
end FormalProof4FHE.HasteBoots.HayateClaimReader
