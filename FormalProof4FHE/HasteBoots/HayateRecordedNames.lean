module
public import FormalProof4FHE.HasteBoots.HayateDigestLog
public import FormalProof4FHE.HasteBoots.HayateManifestRead
public import FormalProof4FHE.HasteBoots.HayateGeometryReader

@[expose] public section
/-!
# Lookup contexts from the recorded backend fields

All helper and slot names come from the current page. For the
direct path, slot roots must equal the indicated commitments.
For stacked paths the next check authenticates the recovered
digest words against the verifier log.
-/
namespace FormalProof4FHE.HasteBoots.HayateRecordedNames

open NativeRootMessage (Digest)
open HayateHistory (Page)
open HayateLocations (Version keyCount)
open HayateGeometry (tables)
open HayateGeometryPlans (Header)
open HayateGeometryBindings (Names directMain directKey Matches)
open HayateManifestReplies (reply reconstructed)
open HayateManifestRead (rotation switching)
open HayateLookupRead (Manifest)
open HayateLookupRequests (main key)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

variable {k s : ℕ} {v : Version}

structure Main (v : Version) (k : ℕ) where
  header : Header (tables v k)
  inner : Digest
  matrix : Digest

structure Key (k : ℕ) where
  header : Header (keyCount k)
  matrix : Digest

def names (v : Version) (k vars : ℕ) (matrix : Digest) (m : Manifest s) : Names v k :=
  if solo : v = .fused ∧ k = 1 then
    cast (by simp [Names,solo]) m.helper
  else cast (by simp [Names,solo]) (reply matrix m vars)

def Main.plan (a : Main v k) (e : ℕ) (z : Page) : HayateGeometryReader.Main v k :=
  ⟨a.header,a.inner,a.matrix,names v k (21+e) a.matrix (rotation z)⟩

def Key.plan (a : Key k) (v : Version) (e : ℕ) (z : Page) : HayateGeometryReader.Key v k :=
  ⟨a.header,a.matrix,names v k (11+e) a.matrix (switching z)⟩

variable {e : ℕ} (z : Page)

theorem direct (a : Main .fused 1) (b : Key 1) :
    (a.plan 0 z).expected 0 = ⟨(rotation z).helper,a.matrix,a.header.commit ∘ directMain⟩ ∧
    (b.plan .fused 0 z).expected 0 = ⟨(switching z).helper,b.matrix,b.header.commit ∘ directKey⟩ :=
  ⟨rfl,rfl⟩

theorem rotate (a : Main v k) (multi : ¬ (v = .fused ∧ k = 1)) (fit : e ≤ 10) :
    (a.plan e z).expected e = rotation z := by
  simp only [HayateGeometryReader.Main.expected,Main.plan,HayateGeometryBindings.rotation,names,
    multi,dite_false,cast_cast,cast_eq]
  exact reconstructed _ _ (by omega) (by unfold TranscriptFrame.lengthLimit; omega) (by decide)

theorem switch (b : Key k) (multi : ¬ (v = .fused ∧ k = 1)) (fit : e ≤ 10) :
    (b.plan v e z).expected e = switching z := by
  simp only [HayateGeometryReader.Key.expected,Key.plan,HayateGeometryBindings.switching,names,
    multi,dite_false,cast_cast,cast_eq]
  exact reconstructed _ _ (by omega) (by unfold TranscriptFrame.lengthLimit; omega) (by decide)

theorem main_bound (a : Main v k) (multi : ¬ (v = .fused ∧ k = 1)) (fit : e ≤ 10) :
    Matches main (2^e*2^21) 0 z ((a.plan e z).expected e) := by
  rw [rotate z a multi fit]
  exact fun _ h => (HayateManifestRead.main_sent h).symm

theorem key_bound (b : Key k) (multi : ¬ (v = .fused ∧ k = 1)) (fit : e ≤ 10) :
    Matches key (k*2^11) 18 z ((b.plan v e z).expected e) := by
  rw [switch z b multi fit]
  exact fun _ h => (HayateManifestRead.key_sent h).symm

end
end FormalProof4FHE.HasteBoots.HayateRecordedNames
