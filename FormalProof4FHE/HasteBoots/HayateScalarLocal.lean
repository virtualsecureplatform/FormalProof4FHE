module
public import FormalProof4FHE.HasteBoots.HayateScalarSource
public import FormalProof4FHE.HasteBoots.HayateSourceSelection

@[expose] public section
/-!
# Logical source values recovered from the selected stage

The index used by the local scalar check is also an index in
the decoded request. A singleton query fixes the entire point,
including the high coordinates of lifted rows.
-/
namespace FormalProof4FHE.HasteBoots.HayateScalarLocal

open HayateGoldSix (K)
open HayateAtomic (F)
open HayateReadRows (Plan)
open HayateLocations (Version count keyCount)
open HayateLookupSources (half switching)
open HayateGeometry (Rotation Switching)
open HayateGeometryPlans (maps)
open HayateBase (rows overBase)
open HayateBundles (Matrix Tuple Code)
open HayateTableAliases (Compatible)
open HayateDeferredLayout (Source)
open HayateDeferredStages (Valid Slot queries ntt column forTable)
open HayateDeferredTop (logical)
open HayateDeferredParser (dimension)
open HayateDeferredBytes (Question)
open HayateScalarMatrix (vector injective)
open HayateScalarQuery (Broadcast)
open HayateGateProjection (Values whereAt Local)
open HayateTerminalAnswers (useAt computed at_index)
open HayateTerminalMessages (start)
open HayateSourceSelection (Found Listed)
open WhirSharedSumcheck (folds)
open WhirBatchFold (Bank)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {v : Version} {r k n : ℕ} {q : Question} {xs : List K}

theorem selected {p : Plan r} {lift : Bool} {u : Source p} {s : Slot u}
    {h : Valid u lift} {a : Values lift k} {f : Bank F r}
    (stage : s.val = start lift k + 2) (plain : (ntt u s).isSome = false)
    (one : (queries u s).val = [q])
    (check : Local p v (useAt u (computed u h f)) a) (g : Fin k)
    (j : Fin (HayateFirstSource.count lift)) {i : Fin p.count}
    (found : Found (h.stage s) (whereAt p v lift k g.val j.val) i) :
    ∃ t, p.layout.commit t = p.layout.commit i ∧ p.layout.rows t = p.layout.rows i ∧
      vector (a g j) = logical p f (dimension lift) false q t (forTable u t) := by
  obtain ⟨x,pos,tag,sizes⟩ := found
  obtain ⟨w,use,eq⟩ := check g j
  let m : Fin (queries u s).val.length := ⟨0,by simp [one]⟩
  have val : (queries u s).val[m.val] = q := by simp [m,one]
  rw [← stage,← pos,← show m.val = 0 from rfl] at use
  have answer := ((at_index u _ s x m w).mp use).2
  simp only [computed,plain,val] at answer
  exact ⟨_,tag,sizes,eq.symm.trans answer.symm⟩

theorem rotation {p : Plan (count v k)} {ys : Matrix n (count v k)} {c : Code n 18}
    {w : Tuple (count v k)} {u : Source p} {s : Slot u} {h : Valid u true}
    {a : Values true k} (shape : Rotation v k p) (agree : Compatible p ys)
    (base : overBase c ys) (mem : w ∈ c.list ys)
    (layout : u.layout = some (maps v k p)) (listed : Listed u s v true k)
    (stage : s.val = start true k + 2) (plain : (ntt u s).isSome = false)
    (one : (queries u s).val = [q]) (form : Broadcast q xs) (size : xs.length = 21)
    (check : Local p v (useAt u (computed u h (rows 18 w))) a) (g : Fin k) (j : Fin 18) :
    a g j = folds xs (half v j w g.val) 0 := by
  obtain ⟨i,num,_⟩ := (HayateSourceGeometry.rotation shape g j 0).1
  have found := HayateSourceSelection.rotation shape (h.stage s) listed g.isLt j.isLt num
  obtain ⟨t,tag,sizes,eq⟩ := selected stage plain one check g j found
  simp only [forTable,layout,Option.map_some,logical,dimension,ite_true,
    HayateGeometryAnswers.unfolds] at eq
  exact injective (eq.trans (HayateScalarSource.rotation shape agree base mem form size g j
    num tag sizes))

theorem key {p : Plan (keyCount k)} {ys : Matrix n (keyCount k)} {c : Code n 11}
    {w : Tuple (keyCount k)} {u : Source p} {s : Slot u} {h : Valid u false}
    {a : Values false k} (shape : Switching k p) (agree : Compatible p ys)
    (base : overBase c ys) (mem : w ∈ c.list ys) (listed : Listed u s v false k)
    (stage : s.val = start false k + 2) (plain : (ntt u s).isSome = false)
    (one : (queries u s).val = [q]) (form : Broadcast q xs) (size : xs.length = 11)
    (check : Local p v (useAt u (computed u h (rows 11 w))) a) (g : Fin k) (j : Fin 25) :
    a g j = folds xs (switching v j w g.val) 0 := by
  have layout : u.layout = none := by
    have e := h.grouped
    cases he : u.layout <;> simp [he] at e ⊢
  obtain ⟨i,num,_⟩ := HayateSourceGeometry.switching shape v g j
  have found := HayateSourceSelection.switching shape (h.stage s) listed g.isLt j.isLt num
  obtain ⟨t,tag,sizes,eq⟩ := selected stage plain one check g j found
  simp only [forTable,layout,Option.map_none,logical] at eq
  exact injective (eq.trans (HayateScalarSource.key shape agree base mem form size g j
    num tag sizes))

end
end FormalProof4FHE.HasteBoots.HayateScalarLocal
