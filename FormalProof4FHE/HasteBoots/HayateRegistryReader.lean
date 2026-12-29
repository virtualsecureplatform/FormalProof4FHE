module
public import FormalProof4FHE.HasteBoots.HayateLookupManifest

@[expose] public section
/-!
# Six phase readers with fixed lookup registries

These plans have no field for requests, lookup tables, virtual
columns or source routes. The registry is checked at precisely
the lookup phase, starting after the role's initial product checks.
-/
namespace FormalProof4FHE.HasteBoots.HayateRegistryReader

open HayateProfiles (Tape)
open HayateHistory (Page)
open HayateNative (Batch)
open HayateReadProducts (Tables Maps Final)
open HayateHadamard (Data)
open HayateMatrix (Source)
open HayateEquality (Track)
open NativeRootMessage (Digest)
open HayateLocations (Version count keyCount)
open HayateLookupRead (rotation switching)
open HayateNativeReader (Context)
open scoped Classical
noncomputable section

structure Rotation (r : ℕ) where
  rows : HayateReadRows.Plan r
  inner : Digest
  matrix : Digest

structure Switch (r : ℕ) where
  rows : HayateReadRows.Plan r
  size : rows.count = r
  matrix : Digest

abbrev FusedPlan (b : Batch) := Rotation b.rows16 × Data b.rows16 18 17 16 b.pred ×
  (Fin b.gates → Maps b.rows16)
abbrev PrefixPlan (b : Batch) := Rotation b.rows17 × Data b.rows17 18 17 16 b.pred ×
  Final b.rows17 b.gates b.bits
abbrev KeyPlan (b : Batch) := Switch b.keyRows ×
  (Fin b.gates → Source b.keyRows 11 (Track.full 8).vars) ×
  Data b.keyRows 11 7 13 b.pred × (Fin b.gates → Tables b.keyRows 11 7)
abbrev One16 := Rotation 162 × Data 162 18 17 16 0 × Maps 162
abbrev One17 := Rotation 156 × Data 156 18 17 16 0 × Final 156 1 0
abbrev OneKey := Switch 39 × Source 39 11 (Track.full 8).vars × Data 39 11 7 13 0 × Tables 39 11 7


variable {v : Version} {k e r : ℕ} {A : Type}

def rotate (v : Version) (k e start : ℕ)
    (provide : Context (Rotation (count v k) × A)) :
    Context (HayateSparseReader.Rotation (count v k) × A) :=
  fun z l => (provide z l).map fun a =>
    (⟨a.1.rows,a.1.inner,rotation v k e z (l.length-start),a.1.matrix⟩,a.2)

def switch (v : Version) (k e start : ℕ) (provide : Context (Switch (keyCount k) × A)) :
    Context (HayateSparseReader.Switch (keyCount k) × A) :=
  fun z l => (provide z l).map fun a =>
    (⟨a.1.rows,a.1.size,switching v k e z (l.length-start),a.1.matrix⟩,a.2)

def fused (b : Batch) (provide : Context (FusedPlan b)) : Context (HayateSparseReader.FusedPlan b) :=
  rotate .fused b.gates b.bits HayateSchedule.mainEarly.length provide

def prefixed (b : Batch) (provide : Context (PrefixPlan b)) :
    Context (HayateSparseReader.PrefixPlan b) :=
  rotate .prefixed b.gates b.bits HayateSchedule.mainEarly.length provide

def keys (v : Version) (b : Batch) (provide : Context (KeyPlan b)) : Context (HayateSparseReader.KeyPlan b) :=
  switch v b.gates b.bits (HayateSchedule.keyEarly b.gates).length provide

def one16 (provide : Context One16) : Context HayateSparseReader.One16 :=
  rotate .fused 1 0 HayateSingle.mainEarly.length provide

def one17 (provide : Context One17) : Context HayateSparseReader.One17 :=
  rotate .prefixed 1 0 HayateSingle.mainEarly.length provide

def oneKey (v : Version) (provide : Context OneKey) : Context HayateSparseReader.OneKey :=
  switch v 1 0 HayateSingle.keyEarly.length provide

theorem rotated (provide : Context (Rotation (count v k) × A)) (z : Page) (l : List Tape)
    (a : HayateSparseReader.Rotation (count v k) × A) (start : ℕ)
    (ok : rotate v k e start provide z l = some a) :
    a.1.lookup = rotation v k e z (l.length-start) := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  rfl

theorem switched (provide : Context (Switch (keyCount k) × A)) (z : Page) (l : List Tape)
    (a : HayateSparseReader.Switch (keyCount k) × A) (start : ℕ)
    (ok : switch v k e start provide z l = some a) :
    a.1.lookup = switching v k e z (l.length-start) := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRegistryReader
