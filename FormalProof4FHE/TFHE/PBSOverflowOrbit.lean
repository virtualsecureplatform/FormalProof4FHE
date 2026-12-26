module
public import FormalProof4FHE.TFHE.PBSOverflowNumbers
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
open scoped Classical
variable {Y : Type} [Fintype Y] [Nonempty Y] (f : Y → Y)

/-- The image of the state space after exactly j transitions. -/
def reach : ℕ → Finset Y
  | 0 => Finset.univ
  | j+1 => (reach j).image f

omit [Nonempty Y] in
theorem descending (j : ℕ) : reach f (j+1) ⊆ reach f j := by
  induction j with
  | zero => exact Finset.subset_univ _
  | succ j ih =>
    exact Finset.image_mono f ih

omit [Nonempty Y] in
theorem entered (x : Y) (j : ℕ) : f^[j] x ∈ reach f j := by
  induction j with
  | zero => exact Finset.mem_univ _
  | succ j ih =>
    rw [reach,Function.iterate_succ_apply']
    exact Finset.mem_image_of_mem _ ih

omit [Nonempty Y] in
theorem decrease (j : ℕ) :
    reach f (j+1) = reach f j ∨ (reach f (j+1)).card + (j+1) ≤ Fintype.card Y := by
  have strict (i : ℕ) (h : reach f (i+1) ≠ reach f i) :
      (reach f (i+1)).card < (reach f i).card :=
    Finset.card_lt_card (show reach f (i+1) ⊂ reach f i from
      ⟨descending f i, fun h' => h (Finset.Subset.antisymm (descending f i) h')⟩)
  induction j with
  | zero =>
    refine or_iff_not_imp_left.mpr fun h => ?_
    have he := strict 0 h
    rw [show reach f 0 = Finset.univ by rfl,Finset.card_univ] at he
    omega
  | succ j ih =>
    refine or_iff_not_imp_left.mpr fun h => ?_
    have he := strict (j+1) h
    rcases ih with e|v
    · exact False.elim (h (congrArg (Finset.image f) e))
    omega

theorem stable (j : ℕ) (hj : Fintype.card Y ≤ j+1) :
    reach f (j+1) = reach f j := by
  refine (decrease f j).resolve_right ?_
  intro h
  obtain ⟨x⟩ := ‹Nonempty Y›
  have hp := Finset.card_pos.mpr (show (reach f (j+1)).Nonempty from ⟨_,entered f x (j+1)⟩)
  omega

theorem reversible (j : ℕ) (hj : Fintype.card Y ≤ j+1) :
    Set.InjOn f (↑(reach f j) : Set Y) :=
  Finset.injOn_of_card_image_eq (congrArg Finset.card (stable f j hj))

theorem recover (j : ℕ) (hj : Fintype.card Y ≤ j+1) :
    ∃ g : Y → Y, ∀ y ∈ reach f j, g (f y) = y := by
  let g : Y → Y := fun z => if h : ∃ y ∈ reach f j, f y = z then h.choose else z
  refine ⟨g,?_⟩
  intro y hy
  have he : ∃ x ∈ reach f j, f x = f y := ⟨y,hy,rfl⟩
  unfold g
  rw [dite_eq_left he]
  exact reversible f j hj he.choose_spec.1 hy he.choose_spec.2
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
