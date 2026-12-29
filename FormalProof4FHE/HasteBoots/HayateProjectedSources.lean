module
public import FormalProof4FHE.HasteBoots.HayateScalarLocal
public import FormalProof4FHE.HasteBoots.HayateProjectionGuard

@[expose] public section
/-!
# The sent terminal sources evaluate the normalized candidate

The same candidate must satisfy the WHIR claims at every
referenced row. The digest checks use the final received word.
No assumption on the contents of a missing gate is needed.
-/
namespace FormalProof4FHE.HasteBoots.HayateProjectedSources

open HayateGoldSix (K)
open HayateReadRows (Plan)
open HayateReadOpening (Entry)
open HayateLocations (Version count keyCount)
open HayateGeometry (Rotation Switching)
open HayateGeometryPlans (Consistent)
open HayateBase (overBase)
open HayateBundles (Matrix Tuple Code)
open HayateTableAliases (Compatible)
open HayateLookupSources (half switching)
open HayateDeferredParser (readEntry)
open HayateDeferredEval (Correct)
open HayateStageView (Ordered equal)
open HayateProjectionGuard (Guard recovered child)
open HayateGateProjection (target padded)
open HayateSourceSelection (parsed)
open HayateLookupPoint (full)
open HayateTerminalAnswers (rows field)
open HayateTerminalMessages (finished)
open HayateScalarMatrix (Padded element)
open HayateHistory (Page)
open HayatePayload (atSlot)
open HayateProfiles (Tape)
open NativeRootMessage (Digest)
open WhirSharedSumcheck (folds)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

variable {v : Version} {k e n s : ℕ} {ctx : Digest} {z : Page} {l : List Tape}

def Sent (z : Page) (lift : Bool) (x : Fin s → K) :=
  ∃ c, atSlot (finished z lift) "Mult-GKR terminal sources v1" 0 = some (rows.encode c) ∧
    c.val.length = s ∧ ∀ j : Fin s, ∃ w, c.val[j.val]? = some w ∧
      w.val.length = 8 ∧ Padded (field w) ∧ element (field w) = x j

theorem unique {lift : Bool} {x y : Fin s → K} (a : Sent z lift x) (b : Sent z lift y) :
    x = y := by
  obtain ⟨c,h,_,valid⟩ := a
  obtain ⟨c',h',_,valid'⟩ := b
  obtain rfl := HayateTerminalMessages.unique (c := rows) h h'
  funext i
  obtain ⟨w,r,_,_,x⟩ := valid i
  obtain ⟨w',r',_,_,y⟩ := valid' i
  obtain rfl := Option.some.inj (r.symm.trans r')
  exact x.symm.trans y

theorem rotation {p : Plan (count v k)} {ys : Matrix n (count v k)} {c : Code n 18}
    {w : Tuple (count v k)} {a : Entry (count v k)}
    (size : k ≤ 2^e) (shape : Rotation v k p) (layout : Consistent v k p z)
    (agree : Compatible p ys) (base : overBase c ys) (mem : w ∈ c.list ys)
    (ord : Ordered p ctx true z (HayateStageOrder.rotation v k (equal p)))
    (guard : Guard p v k e ctx true z l) (read : readEntry p ctx true k z = some a)
    (ok : Correct a (HayateBase.rows 18 w) 18) :
    Sent z true (fun j : Fin 18 =>
      folds (full true k e l) (HayateLookupSources.rotation v k e j w) 0) := by
  obtain ⟨_,u,src,⟨s,q,stage,plain,one,form⟩,h,x,localOk,post⟩ := recovered guard read ok
  have order := parsed (v := v) (lift := true) (k := k) ord src stage
  have map := (HayateGeometryPlans.from_source layout src).1
  have eq : target l e x = (fun j => folds (full true k e l)
      (HayateLookupSources.rotation v k e j w) 0) := by
    funext j
    refine padded (lift := true) size _ (half v j w) ?_ ?_
    · exact fun g => HayateScalarLocal.rotation shape agree base mem map order stage plain one
        form (HayateLookupPoint.length true k e l).1 localOk g j
    intro i lo _
    funext t
    simp [half,not_lt.mpr lo]
  exact eq ▸ (show Sent z true (target l e x) from child post)

theorem key {p : Plan (keyCount k)} {ys : Matrix n (keyCount k)} {c : Code n 11}
    {w : Tuple (keyCount k)} {a : Entry (keyCount k)}
    (size : k ≤ 2^e) (shape : Switching k p)
    (agree : Compatible p ys) (base : overBase c ys) (mem : w ∈ c.list ys)
    (ord : Ordered p ctx false z (HayateStageOrder.switching v k (equal p)))
    (guard : Guard p v k e ctx false z l) (read : readEntry p ctx false k z = some a)
    (ok : Correct a (HayateBase.rows 11 w) 11) :
    Sent z false (fun j : Fin 25 =>
      folds (full false k e l) (HayateLookupSources.switched v k e j w) 0) := by
  obtain ⟨_,u,src,⟨s,q,stage,plain,one,form⟩,h,x,localOk,post⟩ := recovered guard read ok
  have order := parsed (v := v) (lift := false) (k := k) ord src stage
  have eq : target l e x = (fun j => folds (full false k e l)
      (HayateLookupSources.switched v k e j w) 0) := by
    funext j
    refine padded (lift := false) size _ (switching v j w) ?_ ?_
    · exact fun g => HayateScalarLocal.key shape agree base mem order stage plain one
        form (HayateLookupPoint.length false k e l).1 localOk g j
    intro i lo _
    funext t
    simp [switching,not_lt.mpr lo]
  exact eq ▸ (show Sent z false (target l e x) from child post)

end
end FormalProof4FHE.HasteBoots.HayateProjectedSources
