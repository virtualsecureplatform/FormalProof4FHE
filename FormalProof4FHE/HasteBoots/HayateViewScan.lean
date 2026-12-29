module
public import FormalProof4FHE.HasteBoots.HayateLookupView
public import FormalProof4FHE.HasteBoots.HayateSparseReader

@[expose] public section
/-!
# Identifying a submitted stage from the observed opening phase

The announced header determines table order, row counts and digests.
The opening component of the decoder then pins the normalized
entry, including every physical claim, at its first use.
-/
namespace FormalProof4FHE.HasteBoots.HayateViewScan

open HayateReadRows (Plan)
open HayateTableAliases (Compatible plan)
open HayateViewRows (rows entry)
open HayateInitial (Source)
open HayateHistory (Page)
open HayateAuthenticated (Main Key)
open HayateDeferredParser (readEntry decoded)
open HayateNativeReader (header rotate switch)
open HayateSparseReader (Rotation Switch)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 21000

variable {r b k i : ℕ} {lift : Bool} {z : Page} {prof : Protocol16BlowupProfile}

def shape (p : Plan r) : Plan r :=
  ⟨p.count,HayatePublicLayout.shape p.layout,p.size,p.fits⟩

theorem fixed {p : Plan r} {s : Source lift b r}
    (h : header p = HayateAnnouncements.header s) :
    ∃ size, shape p = shape (plan s size) := by
  rcases p with ⟨n,a,ha,fit⟩
  rcases s with ⟨_,_,c,_,hc,_⟩
  obtain ⟨rfl,layout⟩ := Sigma.mk.inj h
  refine ⟨fit,?_⟩
  have build (x y : HayateTables.Layout n) (hx : x.size = r) (hy : y.size = r)
      (same : x = y) : (⟨n,x,hx,fit⟩ : Plan r) = ⟨n,y,hy,fit⟩ := by
    subst y
    rfl
  exact build (HayatePublicLayout.shape a) (HayatePublicLayout.shape c) ha hc (eq_of_heq layout)

variable (m : Main prof r) (u : Key prof k) (size : r ≤ 138*1024+192) (small : k ≤ 1024)

theorem rotation {a : Rotation r}
    (head : header a.rows = HayateAnnouncements.header m.source)
    (sent : rotate (a.decode k z) z i = some (HayateAnnouncements.main m i)) :
    Compatible a.rows (rows (HayateParcel.main m u size small)) ∧
    readEntry a.rows a.matrix true k z = some (entry (HayateParcel.main m u size small).sent.stage) := by
  obtain ⟨fit,eq⟩ := fixed head
  refine ⟨?_,?_⟩
  · change Compatible (shape a.rows) _
    rw [eq]
    exact HayateViewRows.main m u size small fit
  exact (decoded ..).mpr ((HayateSparseReader.rotation a k z m i).mp sent).1

theorem switching {a : Switch (26*k+13)}
    (head : header a.rows = HayateAnnouncements.header u.source)
    (sent : switch (a.decode k z) z i = some (HayateAnnouncements.key u i)) :
    Compatible a.rows (rows (HayateParcel.key m u size small)) ∧
    readEntry a.rows a.matrix false k z = some (entry (HayateParcel.key m u size small).sent.stage) := by
  obtain ⟨fit,eq⟩ := fixed head
  refine ⟨?_,?_⟩
  · change Compatible (shape a.rows) _
    rw [eq]
    exact HayateViewRows.key m u size small fit
  exact (decoded ..).mpr ((HayateSparseReader.switching a z u i).mp sent).1

end
end FormalProof4FHE.HasteBoots.HayateViewScan
