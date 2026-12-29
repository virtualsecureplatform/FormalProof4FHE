module
public import FormalProof4FHE.HasteBoots.HayateGeometryLayout
public import FormalProof4FHE.HasteBoots.HayateGeometrySwitching

@[expose] public section
/-!
# Protocol-specific commitment headers

Fix the table count, rows, capacity and mode from the public batch.
Only the parameter digest and vector of table commitments enter
the physical plan. A switching commitment has no high variables.
-/
namespace FormalProof4FHE.HasteBoots.HayateGeometryPlans

open NativeRootMessage (Digest)
open HayateReadRows (Plan)
open HayateLocations (Version count keyCount)
open HayateGeometry (height duplicated tables stride Rotation Switching)
open HayateGeometryLayout (native)
open HayateHistory (Page)
open HayateDeferredBytes (Layout rowMaps)
open scoped Classical
noncomputable section

variable {k r : ℕ} {v : Version}

structure Header (n : ℕ) where
  context : Digest
  commit : Fin n → Digest

def rotation (v : Version) (k : ℕ) (small : k ≤ 1024) (h : Header (tables v k)) :
    Plan (count v k) where
  count := tables v k
  layout := ⟨true,h.context,fun i => height v k i.val,h.commit,8,by simp⟩
  size := (HayateGeometry.sum_start v k _).trans (HayateGeometry.end_offset v k)
  fits := by cases v <;> simp only [tables,stride] <;> omega

def switching (k : ℕ) (small : k ≤ 1024) (h : Header (keyCount k)) : Plan (keyCount k) where
  count := keyCount k
  layout := ⟨false,h.context,fun _ => 1,h.commit,1,fun _ _ => rfl⟩
  size := by simp [HayateTables.Layout.size]
  fits := by unfold keyCount; omega

theorem rotation_plan (small : k ≤ 1024) (h : Header (tables v k)) :
    Rotation v k (rotation v k small h) := ⟨rfl,rfl,fun _ => rfl⟩

theorem switching_plan (small : k ≤ 1024) (h : Header (keyCount k)) :
    Switching k (switching k small h) := ⟨rfl,rfl⟩

def maps (v : Version) (k : ℕ) (p : Plan r) : Fin p.count → Layout :=
  fun i => native v k i.val

theorem physical {p : Plan r} (h : Rotation v k p) (i : Fin p.count) :
    HayateDeferredLayout.Fits (p.layout.rows i) (maps v k p i) := by
  rw [h.rows]
  exact HayateGeometryLayout.valid v k _

/-- The layout frame is on the opening child. Earlier children
have no such frame. At the opening, a successful entry read
requires the frame and so this check fixes all its bytes. -/
def Consistent (v : Version) (k : ℕ) (p : Plan r) (z : Page) :=
  ∀ l, rowMaps p z = some l → l = maps v k p

open HayateDeferredLayout (Source readSource)
open HayateDeferredParser (readEntry)
open HayateReadOpening (Entry)
variable {p : Plan r} {z : Page} {ctx : Digest}

theorem from_source (ok : Consistent v k p z) {u : Source p}
    (h : readSource p ctx true z = some u) :
    u.layout = some (maps v k p) ∧ rowMaps p z = some (maps v k p) := by
  simp only [readSource,ite_true,HayateMessageRead.both,Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at h
  obtain ⟨_,_,_,_,l,hl,_,_,rfl⟩ := h
  obtain rfl := ok l hl
  exact ⟨rfl,hl⟩

theorem frame (ok : Consistent v k p z) {e : Entry r} {g : ℕ}
    (h : readEntry p ctx true g z = some e) :
    HayatePayload.atSlot (HayatePayload.child z) "LiftWHIR deferred row layouts v1" 0 =
      some ((NativePrefixCodec.fixed HayateDeferredBytes.layout p.count p.fits).encode
        (maps v k p)) := by
  obtain ⟨_,hs,_⟩ := Option.bind_eq_some_iff.mp h
  exact (HayateDeferredBytes.layouts _ _ _).mp (from_source ok hs).2

end
end FormalProof4FHE.HasteBoots.HayateGeometryPlans
