module
public import FormalProof4FHE.HasteBoots.HayateGeometryAddresses
public import FormalProof4FHE.HasteBoots.HayateLookupWire
public import FormalProof4FHE.HasteBoots.HayateDeferredTop

@[expose] public section
/-!
# Canonical high-variable layouts

Rows three and seven are zero. The two halves of a digit or
borrow table share their three physical rows. An accumulator,
product or key table uses two separate groups of three rows.
-/
namespace FormalProof4FHE.HasteBoots.HayateGeometryLayout

open HayateReadRows (Plan)
open HayateLocations (Version stored count)
open HayateGeometry (height duplicated Rotation)
open HayateDeferredBytes (Layout Question)
open HayateDeferredLayout (Fits item)
open HayateLookupWire (index pack index_of_lt)
open scoped Classical
noncomputable section

def width (dup : Bool) : ℕ := if dup then 3 else 6

def layout (dup : Bool) : Layout :=
  (index (width dup), pack (fun a : Fin 8 => (stored dup a).map index) (by decide))

theorem covered (d : Bool) : ∀ j : Fin (width d), ∃ a : Fin 8, stored d a = some j.val := by
  cases d <;> decide

theorem bounded (d : Bool) (a : Fin 8) (j : ℕ) (eq : stored d a = some j) :
    j < width d ∧ j < 2^64 := by
  cases d <;> simp [stored,width] at eq ⊢ <;> omega

theorem fits (d : Bool) : Fits (width d) (layout d) := by
  have le : width d ≤ 8 := by cases d <;> decide
  refine ⟨index_of_lt (by omega),by cases d <;> decide,le,List.length_ofFn,?_,?_⟩
  · intro j hj
    obtain ⟨a,ha⟩ := List.mem_ofFn.mp hj
    obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [index_of_lt (bounded d a i hi).2]
    exact (bounded d a i hi).1
  intro j
  obtain ⟨a,ha⟩ := covered d j
  refine ⟨index j.val,List.mem_ofFn.mpr ⟨a,?_⟩,index_of_lt (by omega)⟩
  simp only [ha,Option.map_some]

theorem lookup (d : Bool) (a : Fin 8) :
    item (layout d).2 a.val none = (stored d a).map index := by
  simp only [layout,item,pack,List.getElem?_ofFn,a.isLt,↓reduceDIte,Fin.eta,Option.getD_some]

def native (v : Version) (k i : ℕ) := layout (decide (duplicated v k i))

theorem valid (v : Version) (k i : ℕ) : Fits (height v k i) (native v k i) := by
  simpa only [width,decide_eq_true_eq,height,native] using fits (decide (duplicated v k i))

open WhirBatchFold (Bank)
open HayateAtomic (F)
open HayateDeferredTop (row lifted)
variable {r : ℕ} (p : Plan r) (a : Bank F r) (d : ℕ) (x : Bool) (q : Question) (i : Fin p.count)

theorem expansion (dup : Bool) (c : MatrixFold.Cube 3) :
    lifted p a d x q i (layout dup) c =
      match stored dup (FlatMatrixFold.index 3 c) with
      | none => 0
      | some j => row p a d x q i j := by
  unfold lifted
  rw [lookup]
  cases hit : stored dup (FlatMatrixFold.index 3 c) with
  | none => rfl
  | some j => simp [index_of_lt (bounded dup _ j hit).2]

end
end FormalProof4FHE.HasteBoots.HayateGeometryLayout
