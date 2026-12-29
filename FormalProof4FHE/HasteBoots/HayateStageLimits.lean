module
public import FormalProof4FHE.HasteBoots.HayateStageReceipt

@[expose] public section
/-!
# Exact dimensions of the request read on the opening child

An ordered and valid source always meets the general parser's
row limit. The dimensions of the resulting entry are forced even
if some single-gate lookup commitments repeat.
-/
namespace FormalProof4FHE.HasteBoots.HayateStageLimits

open HayateLocations (Version)
open HayateReadRows (Plan)
open HayateDeferredLayout (Source readSource)
open HayateDeferredStages (Valid stages)
open HayateDeferredParser (readEntry decoded dimension)
open HayateReadOpening (Entry)
open HayateStageOrder (rotation switching parts keyParts direct shared)
open HayateStageView (equal Ordered observed total)
open HayateStageQueries (rounds queries rotation_queries switching_queries rotation_stages
  switching_stages)
open HayateStageReceipt (TransformFrame main_used key_used dimensions)
open HayateOpeningCosts (omitted rate single rotation_rows switching_rows rotation_bound
  switching_bound)
open HayateGeometry (Rotation Switching height)
open HayateStagePrefix (Size)
open HayateHistory (Page)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000

variable {r k : ℕ} {p : Plan r} {v : Version} {z : Page}
    {ctx : Digest} {u : Source p} {e : Entry r}

def Main (p : Plan r) (v : Version) (k : ℕ) (d : Size) (z : Page) :=
  d.stages = rounds v k ∧
  d.terms + omitted (direct v k) (equal p) (parts v k)*3 = rate v*k+96 ∧
  d.queries = queries v ∧ d.width = 8 ∧ TransformFrame z (rounds v k)

def Key (p : Plan r) (v : Version) (k : ℕ) (d : Size) (z : Page) :=
  d.stages = 2*k+3 ∧
  d.terms + omitted (direct v k) (equal p) (keyParts v k) = 53*k+13 ∧
  d.queries = shared k ∧ d.width = 8 ∧ TransformFrame z (2*k+3)

theorem main (layout : Rotation v k p) (pos : 0 < k)
    (order : Ordered p ctx true z (rotation v k (equal p)))
    (sent : readEntry p ctx true k z = some e) : Main p v k e.1 z := by
  obtain ⟨steps,terms,n,width,frame⟩ := dimensions order main_used (height v k) layout.rows sent
  rw [rotation_stages] at steps frame
  rw [rotation_queries v pos] at n
  exact ⟨steps,by rw [terms,rotation_rows],n,width,frame⟩

theorem key (layout : Switching k p)
    (order : Ordered p ctx false z (switching v k (equal p)))
    (sent : readEntry p ctx false k z = some e) : Key p v k e.1 z := by
  obtain ⟨steps,terms,n,width,frame⟩ :=
    dimensions order key_used single (p.layout.single layout.mode) sent
  rw [switching_stages] at steps frame
  rw [switching_queries] at n
  exact ⟨steps,by rw [terms,switching_rows],n,width,frame⟩

theorem main_decoded (layout : Rotation v k p)
    (order : Ordered p ctx true z (rotation v k (equal p)))
    (sent : readSource p ctx true z = some u) (ok : Valid u true) :
    readEntry p ctx true k z = some ((stages u ok).entry (dimension true)) := by
  refine (decoded _ _ _ _ _ _).mpr ⟨u,sent,ok,?_,rfl⟩
  rw [total _ _ layout.rows,observed order sent ok]
  refine (rotation_bound _ _ _).trans ?_
  cases v <;> simp only [rate] <;> omega

theorem key_decoded (layout : Switching k p)
    (order : Ordered p ctx false z (switching v k (equal p)))
    (sent : readSource p ctx false z = some u) (ok : Valid u false) :
    readEntry p ctx false k z = some ((stages u ok).entry (dimension false)) := by
  refine (decoded _ _ _ _ _ _).mpr ⟨u,sent,ok,?_,rfl⟩
  rw [total _ single (p.layout.single layout.mode),observed order sent ok]
  exact (switching_bound _ _ _).trans (by omega)

theorem main_bounds (d : Size) (h : Main p v k d z) :
    d.terms ≤ rate v*k+96 ∧ d.queries ≤ 14 := by
  obtain ⟨_,h,q,_,_⟩ := h
  rw [q]
  exact ⟨by omega,by cases v <;> decide⟩

theorem key_bounds (d : Size) (h : Key p v k d z) :
    d.terms ≤ 53*k+13 ∧ d.queries ≤ 6 := by
  obtain ⟨_,h,q,_,_⟩ := h
  rw [q]
  exact ⟨by omega,HayateStageQueries.shared_le k⟩

end
end FormalProof4FHE.HasteBoots.HayateStageLimits
