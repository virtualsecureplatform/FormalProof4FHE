module
public import FormalProof4FHE.HasteBoots.HayateGeometryPlans

@[expose] public section
/-!
# Returning to the table and row named by the parent

The child is constrained to the protocol layout. Consequently
each parent answer evaluates the fixed table, including its
duplicated rows and its prescribed padding.
-/
namespace FormalProof4FHE.HasteBoots.HayateGeometryAnswers

open HayateReadRows (Plan)
open HayateLocations (Version stored)
open HayateGeometry (Rotation Switching duplicated)
open HayateGeometryPlans (Consistent maps)
open HayateGeometryAddresses (At)
open HayateHistory (Page)
open HayateDeferredBytes (Question)
open HayateDeferredLayout (Source readSource item sub)
open HayateDeferredParser (readEntry)
open HayateReadOpening (Entry)
open HayateDeferredTop (logical lifted row)
open HayateDeferredStages (Valid Slot Pos queries ntt original forTable column)
open HayateDeferredEval (Correct low)
open WhirBatchFold (Bank)
open WhirMultiProof (baseValue)
open HayateAtomic (F)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {v : Version} {r k : ℕ} {p : Plan r} (a : Bank F r)
  {ctx : Digest} {z : Page} {e : Entry r}

def table (v : Version) (k : ℕ) (p : Plan r) (a : Bank F r)
    (x : Bool) (q : Question) (i : Fin p.count) : HayateMatrix.Table 3 := fun c =>
  match stored (decide (duplicated v k i.val)) (FlatMatrixFold.index 3 c) with
  | none => 0
  | some j => row p a 18 x q i j

theorem address (x : Bool) (q : Question) {t j : ℕ} {y : Fin r} (h : At p t j y)
    (i : Fin p.count) (hi : i.val = t) :
    row p a 18 x q i j = low 18 x q (a y) := by
  obtain ⟨b,hb,l,rfl,rfl⟩ := h
  obtain rfl := Fin.ext (hi.trans hb.symm)
  simp only [row,l.isLt,↓reduceDIte,Fin.eta]

theorem at_block (x : Bool) (q : Question) {t j : ℕ} {y : Fin r} (h : At p t j y)
    (i : Fin p.count) (hi : i.val = t) (b : Fin 8)
    (found : stored (decide (duplicated v k i.val)) b = some j) :
    table v k p a x q i ((FlatMatrixFold.index 3).symm b) = low 18 x q (a y) := by
  simp only [table,Equiv.apply_symm_apply,found]
  exact address a x q h i hi

theorem pad (v : Version) (k : ℕ) (x : Bool) (q : Question) (i : Fin p.count) (b : Fin 8)
    (h : b.val%4 = 3) :
    table v k p a x q i ((FlatMatrixFold.index 3).symm b) = 0 := by
  simp [table,stored,h]

theorem unfolds (v : Version) (k : ℕ) (x : Bool) (q : Question) (i : Fin p.count) :
    lifted p a 18 x q i (maps v k p i) = table v k p a x q i := by
  funext c
  exact HayateGeometryLayout.expansion _ _ _ _ _ _ _ c

def Main (v : Version) (k : ℕ) (u : Source p) (h : Valid u true) :=
  ∀ (s : Slot u) (j : Pos u s) (m : Fin (queries u s).val.length) (lane : Fin 8),
    let i := (column u s (h.stage s) j).table
    let q := (queries u s).val[m.val]
    (HayateDeferredWeights.point q 3 15).fold
      (table v k p a (ntt u s).isSome q i) lane =
        baseValue (item (sub (sub (original u s) j.val) m.val) lane.val 0)

theorem rotation (shape : Consistent v k p z)
    (h : readEntry p ctx true k z = some e) (ok : Correct e a 18) :
    ∃ u : Source p, readSource p ctx true z = some u ∧ ∃ valid : Valid u true,
      Main a v k u valid := by
  obtain ⟨u,source,valid,all⟩ := HayateDeferredTop.parent a h ok
  refine ⟨u,source,valid,?_⟩
  have eq := (HayateGeometryPlans.from_source shape source).1
  intro s j m lane
  have val := all s j m lane
  simp only [forTable,eq,Option.map_some,logical,HayateDeferredParser.dimension,ite_true,
    unfolds] at val
  exact val

def Plain (u : Source p) (h : Valid u false) :=
  ∀ (s : Slot u) (j : Pos u s) (m : Fin (queries u s).val.length) (lane : Fin 8),
    let i := (column u s (h.stage s) j).table
    let q := (queries u s).val[m.val]
    row p a 11 (ntt u s).isSome q i 0 lane =
      baseValue (item (sub (sub (original u s) j.val) m.val) lane.val 0)

theorem switching (h : readEntry p ctx false k z = some e) (ok : Correct e a 11) :
    ∃ u : Source p, readSource p ctx false z = some u ∧ ∃ valid : Valid u false,
      Plain a u valid := by
  obtain ⟨u,source,valid,all⟩ := HayateDeferredTop.parent a h ok
  refine ⟨u,source,valid,?_⟩
  have eq : u.layout = none := by
    have h := valid.grouped
    cases he : u.layout <;> simp [he] at h ⊢
  intro s j m lane
  have val := all s j m lane
  simp only [forTable,eq,Option.map_none,logical] at val
  exact val

theorem single (shape : Switching k p) (x : Bool) (q : Question) (i : Fin p.count) :
    row p a 11 x q i 0 = low 11 x q (a (i.cast shape.count |>.cast shape.size.symm)) := by
  have lt : 0 < p.layout.rows i := by rw [p.layout.single shape.mode]; decide
  have eq : p.global i ⟨0,lt⟩ = (i.cast shape.count).cast shape.size.symm :=
    Fin.ext (shape.address i _)
  simp only [row,lt,↓reduceDIte,eq]

end
end FormalProof4FHE.HasteBoots.HayateGeometryAnswers
