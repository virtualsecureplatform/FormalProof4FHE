module
public import FormalProof4FHE.HasteBoots.WhirHonestEtaCompletion

@[expose] public section
/-! An isolated auxiliary row leaves only three other rows. Every
group of width at least two therefore has the same leader. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestClean
open InputIndexedOracle MeasureTheory
open WhirHonestLayout (Layout)
open WhirGroupSlots (Row)
open WhirHonestParent (Clean)
open WhirHonestRecipeSelection (FirstOnly early)
open WhirHonestEtaCompletion (Failed risk grouped)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirOodBinding (Auxiliary)
open WhirHonestHeader (Header)
noncomputable section

private theorem overlap : ∀ a b c d : Row,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a ≠ b → c ≠ d →
    a = c ∨ a = d ∨ b = c ∨ b = d := by decide +kernel

variable (l : Layout) (first : FirstOnly l)
include first

theorem width : (l.width 0).val = 1 := by
  have h := WhirHonestLayout.zero l 0
  by_contra ne
  have a := l.atSlot 0 0 h
  have b := l.atSlot 0 1 (by omega)
  rw [first _ h] at a
  rw [first _ (by omega)] at b
  omega

private theorem pair (i : Row) (wide : (l.width i).val ≠ 1) :
    l.order i 0 ≠ 0 ∧ l.order i 1 ≠ 0 ∧ l.order i 0 ≠ l.order i 1 := by
  have h := WhirHonestLayout.zero l i
  have h' : 1 < (l.width i).val := by omega
  have nonzero (j : ℕ) (lt : j < (l.width i).val) (eq : l.order i j = 0) : False := by
    have same := (l.same i j lt).1
    rw [eq] at same
    exact wide ((congrArg Fin.val same.symm).trans (width l first))
  refine ⟨nonzero 0 h,nonzero 1 h',?_⟩
  intro eq
  have a := l.atSlot i 0 h
  rw [eq,l.atSlot i 1 h'] at a
  contradiction

theorem leader (i j : Row) (hi : (l.width i).val ≠ 1) (hj : (l.width j).val ≠ 1) :
    l.order i 0 = l.order j 0 := by
  obtain ⟨a,b,ab⟩ := pair l first i hi
  obtain ⟨c,d,cd⟩ := pair l first j hj
  have si := WhirHonestLayout.zero l i
  have sj := WhirHonestLayout.zero l j
  have same (x y : ℕ) (hx : x < (l.width i).val) (hy : y < (l.width j).val)
      (eq : l.order i x = l.order j y) : l.order i 0 = l.order j 0 := by
    have h := (l.same i x hx).2
    rw [eq,(l.same j y hy).2] at h
    exact congrFun h.symm 0
  rcases overlap _ _ _ _ a b c d ab cd with h|h|h|h
  · exact same 0 0 si sj h
  · exact same 0 1 si (by omega) h
  · exact same 1 0 (by omega) sj h
  · exact same 1 1 (by omega) (by omega) h

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)
    (c : Case) (h : Header) (a b d : Memory) (v : ℕ → K)

theorem clean (w : World) : Clean aux l w c a b d :=
  fun i j hi hj _ => leader l first i j hi hj

theorem bound (grind : g = 17 ∨ g = 18) (pos : 0 < c.fuel) :
    law {w | Failed aux l c h a b d v w} ≤ risk aux l c := by
  refine (measure_mono ?_).trans (grouped aux l c h a b d v (early first) grind pos)
  intro w bad
  exact ⟨clean l first aux c a b d w,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestClean
