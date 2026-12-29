module
public import FormalProof4FHE.HasteBoots.HayateSourcePull
public import FormalProof4FHE.HasteBoots.HayateProjectionGuard
public import FormalProof4FHE.HasteBoots.HayateLookupRoutes

@[expose] public section
/-!
# The decoded lookup request covers every registry address

The pull at each physical row is selected in the lookup stage of
the actual request. This covers all addresses, even if a one-gate
request used a smaller number of physical rows.
-/
namespace FormalProof4FHE.HasteBoots.HayateSourceCoverage

open HayateReadRows (Plan)
open HayateReadOpening (Entry)
open HayateLocations (Version count keyCount)
open HayateGeometry (Rotation Switching)
open HayateHistory (Page)
open HayateProfiles (Tape)
open HayateDeferredParser (readEntry decoded)
open HayateStageView (Ordered equal)
open HayateLookupPoint (coords low)
open HayateLookupRoutes (main key mainSlots keySlots)
open HayateSourceSelection (parsed)
open HayateSourcePull (Covers covers)
open HayateTableAliases (Compatible)
open HayateProjectionGuard (Guard)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {W : Type} {k e : ℕ} {v : Version} {ctx : Digest} {z : Page} {l : List Tape}

theorem rotation {p : Plan (count v k)} {ys : Fin (count v k) → W}
    {a : Entry (count v k)} (shape : Rotation v k p) (ok : Compatible p ys)
    (ord : Ordered p ctx true z (HayateStageOrder.rotation v k (equal p)))
    (guard : Guard p v k e ctx true z l) (read : readEntry p ctx true k z = some a)
    (x : Fin (k*54)) : Covers a ys ((coords true k e l).take 18) ((main v k).addr x) := by
  obtain ⟨u,sent,h,_,rfl⟩ := (decoded ..).mp read
  obtain ⟨_,⟨s,q,stage,plain,query,form⟩,_⟩ := guard u sent
  have order := parsed (v := v) (lift := true) (k := k) ord sent stage
  let g := ((mainSlots k).symm x).1
  let i := ((mainSlots k).symm x).2.1
  let t := ((mainSlots k).symm x).2.2
  obtain ⟨b,hb,j,_,eq⟩ := (HayateSourceGeometry.rotation shape g i t).1
  have found := HayateSourceSelection.rotation shape (h.stage s) order g.isLt i.isLt hb
  rw [← show p.global b j = (main v k).addr x from eq]
  exact covers ok h found j query plain form (low true k e l).1 (low true k e l).2

theorem switching {p : Plan (keyCount k)} {ys : Fin (keyCount k) → W}
    {a : Entry (keyCount k)} (shape : Switching k p) (ok : Compatible p ys)
    (ord : Ordered p ctx false z (HayateStageOrder.switching v k (equal p)))
    (guard : Guard p v k e ctx false z l) (read : readEntry p ctx false k z = some a)
    (x : Fin (k*25)) : Covers a ys ((coords false k e l).take 11) ((key v k).addr x) := by
  obtain ⟨u,sent,h,_,rfl⟩ := (decoded ..).mp read
  obtain ⟨_,⟨s,q,stage,plain,query,form⟩,_⟩ := guard u sent
  have order := parsed (v := v) (lift := false) (k := k) ord sent stage
  let g := ((keySlots k).symm x).1
  let i := ((keySlots k).symm x).2
  obtain ⟨b,hb,j,_,eq⟩ := HayateSourceGeometry.switching shape v g i
  have found := HayateSourceSelection.switching shape (h.stage s) order g.isLt i.isLt hb
  rw [← show p.global b j = (key v k).addr x from eq]
  exact covers ok h found j query plain form (low false k e l).1 (low false k e l).2

end
end FormalProof4FHE.HasteBoots.HayateSourceCoverage
