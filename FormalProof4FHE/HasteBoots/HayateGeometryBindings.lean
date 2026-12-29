module
public import FormalProof4FHE.HasteBoots.HayateGeometryPlans
public import FormalProof4FHE.HasteBoots.HayateLookupManifest
public import FormalProof4FHE.HasteBoots.HayateHashInputs

@[expose] public section
/-!
# Lookup commitment selection

In standalone Protocol 16 the registry reuses the commitments
from the opening. In a stacked job the two contexts and all slot
identifiers use domain-separated inputs. The parameter `hash`
represents digest values available to the decoder. Relating these
to the execution's hash log is a separate correspondence check.
-/
namespace FormalProof4FHE.HasteBoots.HayateGeometryBindings

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open HayateGeometryPlans (Header)
open HayateLocations (Version keyCount)
open HayateGeometry (tables)
open HayateHashInputs (stackInput slotInput)
open HayateLookupRead (Manifest Declared)
open HayateLookupManifest (Sent)
open HayateLookupRequests (Spec main key)
open HayateHistory (Page)
open scoped Classical
noncomputable section

variable {s j n k e offset slot i : ℕ} {v : Version} {z : Page}

def directMain (l : Fin 18) : Fin 36 :=
  ⟨if l.val < 16 then l.val else 34+(l.val-16),by split <;> omega⟩

def directKey (l : Fin 25) : Fin 39 :=
  ⟨if l.val < 13 then l.val else 27+(l.val-13),by split <;> omega⟩

theorem main_digits (l : Fin 16) :
    (directMain ⟨l.val,by omega⟩).val = l.val := ite_eq_left l.isLt

theorem main_flags (l : Fin 2) :
    (directMain ⟨16+l.val,by omega⟩).val = 34+l.val := by
  simp [directMain]

theorem key_digits (l : Fin 13) :
    (directKey ⟨l.val,by omega⟩).val = l.val := ite_eq_left l.isLt

theorem key_borrows (l : Fin 12) :
    (directKey ⟨13+l.val,by omega⟩).val = 27+l.val := by
  simp [directKey]

def stacked (s vars : ℕ) (matrix : Digest) (hash : Input → Digest) : Manifest s :=
  let ctx := hash (stackInput matrix (vars-3) 8)
  ⟨hash (stackInput matrix vars 8),ctx,fun j => hash (slotInput ctx j.val)⟩

theorem domains (s vars : ℕ) (matrix : Digest) (hash : Input → Digest) (j : Fin s) :
    ¬ HayateDomains.challenge (stackInput matrix vars 8) ∧
    ¬ HayateDomains.challenge (stackInput matrix (vars-3) 8) ∧
    ¬ HayateDomains.challenge (slotInput (stacked s vars matrix hash).source j.val) :=
  ⟨HayateHashInputs.stacked _ _ _,HayateHashInputs.stacked _ _ _,HayateHashInputs.slot _ _⟩

/-- Direct jobs use one helper identifier. Stacked jobs name
the two contexts and the slots by their prescribed hash inputs. -/
def Names (v : Version) (k : ℕ) : Type :=
  if v = .fused ∧ k = 1 then Digest else Input → Digest

def rotation (v : Version) (k e : ℕ) (h : Header (tables v k)) (matrix : Digest)
    (names : Names v k) : Manifest 18 :=
  if solo : v = .fused ∧ k = 1 then
    let sz : 36 = tables v k := by rw [solo.1,solo.2]; rfl
    ⟨cast (by simp [Names,solo]) names,matrix,fun l => h.commit ((directMain l).cast sz)⟩
  else stacked 18 (21+e) matrix (cast (by simp [Names,solo]) names)

def switching (v : Version) (k e : ℕ) (h : Header (keyCount k)) (matrix : Digest)
    (names : Names v k) : Manifest 25 :=
  if solo : v = .fused ∧ k = 1 then
    let sz : 39 = keyCount k := by rw [solo.2]; rfl
    ⟨cast (by simp [Names,solo]) names,matrix,fun l => h.commit ((directKey l).cast sz)⟩
  else stacked 25 (11+e) matrix (cast (by simp [Names,solo]) names)

theorem one16 (h : Header 36) (l : Header 39) (m r x y : Digest) :
    rotation .fused 1 0 h m x = ⟨x,m,h.commit ∘ directMain⟩ ∧
    switching .fused 1 0 l r y = ⟨y,r,l.commit ∘ directKey⟩ := ⟨rfl,rfl⟩

def Matches (spec : Fin j → Spec s) (n offset : ℕ) (z : Page) (m : Manifest s) :=
  ∀ t, Sent spec n offset z t → t = m

theorem pinned {spec : Fin j → Spec s} {h : j < 2^64} {m : Manifest s}
    (ok : Matches spec n offset z m) (read : Declared spec h n slot offset z i) :
    Sent spec n offset z m := by
  obtain ⟨t,ht⟩ := read.same
  exact ok t ht ▸ ht

theorem rotation_exact {m : Manifest 18} (ok : Sent main n 0 z m) : Matches main n 0 z m :=
  fun _ h => HayateLookupManifest.unique (by decide) HayateLookupManifest.rotation h ok

theorem switching_exact {m : Manifest 25} (ok : Sent key n 18 z m) : Matches key n 18 z m :=
  fun _ h => HayateLookupManifest.unique (by decide) HayateLookupManifest.switching h ok

end
end FormalProof4FHE.HasteBoots.HayateGeometryBindings
