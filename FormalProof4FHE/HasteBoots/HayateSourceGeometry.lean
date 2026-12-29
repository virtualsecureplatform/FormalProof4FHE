module
public import FormalProof4FHE.HasteBoots.HayateSourceOrder
public import FormalProof4FHE.HasteBoots.HayateGeometrySwitching
public import FormalProof4FHE.HasteBoots.HayateLookupSources
public import FormalProof4FHE.HasteBoots.HayateTableAliases

@[expose] public section
/-!
# Local row numbers of all lookup sources

Rotation digits and borrows occupy exactly three rows per table.
Switching digits and borrows each occupy one row. The one-gate
ordering puts the v16 borrows after the shared keys in both roles.
-/
namespace FormalProof4FHE.HasteBoots.HayateSourceGeometry

open HayateReadRows (Plan)
open HayateLocations (Version count keyCount mainRow flagRow perGate)
open HayateGeometryAddresses (At located block)
open HayateGeometry (Rotation Switching stride tables height duplicated start within)
open HayateLookupSources (rotationAddr switchAddr)
open HayateSourceOrder (actual number direct_iff)
open HayateStageOrder (width direct)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {v : Version} {k : ℕ}

theorem widths (v : Version) : width v = stride v := by cases v <;> rfl

theorem rotation {p : Plan (count v k)} (h : Rotation v k p)
    (g : Fin k) (i : Fin 18) (a : Fin 3) :
    At p (actual v true k g.val i.val) a.val (rotationAddr v g i a) ∧
      height v k (actual v true k g.val i.val) = 3 := by
  by_cases order : v = .fused ∧ k = 1
  · obtain ⟨rfl,rfl⟩ := order
    rw [HayateSourceOrder.solo g.isLt]
    constructor
    · apply located h <;>
        simp [HayateFirstSource.table,rotationAddr,tables,stride,flagRow,mainRow,
          perGate,height,duplicated,start] <;> split_ifs <;> (first | omega | dsimp only)
      omega
    simp [height,duplicated,HayateFirstSource.table]
    split_ifs <;> omega
  have lo : 19 ≤ stride v := by cases v <;> decide
  have hi : 6 ≤ perGate v := by cases v <;> decide
  have off : ¬ direct v k = true := mt direct_iff.mp order
  simp only [actual,ite_true,widths,ite_eq_right off,number,rotationAddr]
  by_cases small : i.val < 16
  · obtain ⟨lt,eq,sz⟩ := block g i.val (by omega) order
    rw [ite_eq_left small,dite_eq_left small]
    have e : height v k (stride v*g.val+i.val) = 3 := sz.trans (ite_eq_left (.inl small))
    refine ⟨located h _ _ _ lt (by rw [e]; omega) ?_,e⟩
    rw [eq,within,ite_eq_left small,mainRow]
    dsimp only
    omega
  rw [ite_eq_right small,dite_eq_right small,Nat.add_assoc]
  let t := stride v-2+(i.val-16)
  have bounds : 17 ≤ t ∧ stride v-2 ≤ t ∧ t < stride v := by unfold t; omega
  obtain ⟨lt,eq,sz⟩ := block g t bounds.2.2 order
  have e : height v k (stride v*g.val+t) = 3 := sz.trans (ite_eq_left (.inr bounds.2.1))
  refine ⟨located h _ _ _ lt (by rw [e]; omega) ?_,e⟩
  rw [eq,within,ite_eq_right (by omega),ite_eq_right (by omega),
    flagRow,dite_eq_right order,mainRow]
  unfold t
  dsimp only
  omega

theorem switching {p : Plan (keyCount k)} (h : Switching k p) (v : Version)
    (g : Fin k) (i : Fin 25) :
    At p (actual v false k g.val i.val) 0 (switchAddr v g i) := by
  have e : actual v false k g.val i.val = (switchAddr v g i).val := by
    simp only [actual,number,Bool.false_eq_true,ite_false,switchAddr,HayateLocations.keyDigit,
      HayateLocations.borrow,direct_iff]
    split_ifs <;> simp only
    omega
  rw [e]
  exact HayateGeometrySwitching.located h _

end
end FormalProof4FHE.HasteBoots.HayateSourceGeometry
