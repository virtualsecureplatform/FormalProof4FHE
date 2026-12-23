module
public import FormalProof4FHE.TFHE.PBSMergeWalk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)

/-- A stopped trajectory. Only keys still in the main tail estimate are
retained. Paths end at a failure or a return to a labeled rotation state. -/
def keep (i : ℕ) (k : Key) (m : Inputs 1) :=
  ¬exceptional k.1 ∧ (∀ l ≤ i, good t b d k m l) ∧
    Set.InjOn (tagAt t b k m) (Set.Iic (i+1))

theorem restrict (i : ℕ) (k : Key) (m : Inputs 1) (h : keep t b d (i+1) k m) :
    keep t b d i k m :=
  ⟨h.1,fun l hl => h.2.1 l (Nat.le_succ_of_le hl),
    h.2.2.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ _))⟩

theorem no_return (k : Key) (m : Inputs 1) (j : ℕ)
    (h : ∀ i < j, good t b d k m i) (hf : ¬good t b d k m j) :
    Set.InjOn (tagAt t b k m) (Set.Iic j) := by
  have hs (u v : ℕ) (hu : u < v) (hv : v ≤ j) (he : tagAt t b k m u = tagAt t b k m v) :
      False := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hv
    have hx := tags t b k m he n
    simp only [tagAt,Prod.mk.injEq] at hx
    apply hf
    rw [good,←hx.1,←hx.2]
    exact h (u+n) (by omega)
  exact fun u hu v hv he => le_antisymm (le_of_not_gt fun hh => hs v u hh hu he.symm)
    (le_of_not_gt fun hh => hs u v hh hv he)

def incident (j : ℕ) (w : Key × Inputs 1) :=
  keep t b d j w.1 w.2 ∧ alert t (state t b j w.1 w.2) (intended b j) d w.1

theorem step_fail (k : Key) (m : Inputs 1) (g : ℕ)
    (h : ¬exceptional k.1) (h₀ : good t b d k m 0)
    (hf : ∃ i < g+1, ¬good t b d k m i) :
    ∃ i < g, incident t b d i (k,m) := by
  classical
  let P := fun i => ¬good t b d k m i
  have he : ∃ i, P i := by obtain ⟨i,_,hi⟩ := hf;exact ⟨i,hi⟩
  let l := Nat.find he
  have hl : l < g+1 := by obtain ⟨i,hi,hn⟩ := hf;exact lt_of_le_of_lt (Nat.find_min' he hn) hi
  have hs : ∀ i < l, good t b d k m i := fun i hi => not_not.mp (Nat.find_min he hi)
  have hn : ¬good t b d k m l := Nat.find_spec he
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (show l ≠ 0 from fun h => hn (h.symm ▸ h₀))
  rw [hj] at hs hn hl
  refine ⟨j,by omega,⟨h,fun i hi => hs i (by omega),no_return t b d k m _ hs hn⟩,
    h,hs j (by omega),?_⟩
  rw [good,transition,intended_next] at hn
  exact hn
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
