module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSaltOrder

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSaltPrefix
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Slot Reply coins)
open WhirDynamicFiber (iid)
open WhirDynamicSecurity (experiment)
open WhirConcreteV13ClassicalDomain (Raw session)
open WhirMultiObserve (Seen)
open WhirNativeFractionActivationGame (Schedule)
open scoped Classical
noncomputable section

variable {n : ℕ} (fit : n ≤ 2^64) (x : Raw n)
    (free : Fin n → Prop) (g : Schedule n)

open WhirNativeFractionSaltOrder (order)
variable (a b : Fin n → Salt) (w : World)

theorem sameSlot (i : Fin n) (eq : a i = b i) :
    session fit (a,w) i = session fit (b,w) i := Prod.ext eq rfl

/-- If two completed streams agree, the two walks must consume the
same slots in the same order. Equal salt values on distinct slots work
without any exceptional case. -/
theorem matched (agree : ∀ i, ¬free i → a i = b i) (s t : List Salt)
    (eq : (order fit (a,w) free g).map a ++ s = (order fit (b,w) free g).map b ++ t) :
    order fit (a,w) free g = order fit (b,w) free g := by
  induction g generalizing free with
  | done => rfl
  | external q k ih => exact ih _ free agree eq
  | probe i z q k ih => exact ih _ free agree eq
  | reveal i q k ih =>
    by_cases h : free i
    · simp only [order,ite_eq_left h]
    · have same := sameSlot fit a b w i (agree i h)
      simp only [order,ite_eq_right h,same] at eq ⊢
      exact ih _ free agree eq
  | activate i h k ih =>
    by_cases used : free i
    · simp only [order,ite_eq_left used,List.map_cons,List.cons_append,List.cons.injEq] at eq ⊢
      have step : ∀ j, ¬ (free j ∧ i ≠ j) → a j = b j := by
        intro j bad
        by_cases atIndex : i = j
        · exact atIndex ▸ eq.1
        · exact agree j fun ok => bad ⟨ok,atIndex⟩
      exact ⟨trivial,ih _ step eq.2⟩
    · simp only [order,ite_eq_right used] at eq ⊢
      exact ih _ agree eq

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSaltPrefix
