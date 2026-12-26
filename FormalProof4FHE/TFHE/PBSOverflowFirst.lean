module
public import FormalProof4FHE.TFHE.PBSOverflowLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
open Merge (Frame Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable {d : ℕ}
open Merge (good)

theorem detect (hd : 42 ≤ d) (g : ℕ) (w : Key × Inputs 1)
    (ha : ActiveKey (secret w.1.1)) (h₀ : good t b d w.1 w.2 0)
    (hf : ∃ i < g+1, ¬good t b d w.1 w.2 i) :
    visited t b d (Finset.range g) w := by
  induction g with
  | zero =>
    obtain ⟨i,hi,h⟩ := hf
    exact False.elim (h ((show 0 = i by omega) ▸ h₀))
  | succ g ih =>
    by_cases h : ∃ i < g+1, ¬good t b d w.1 w.2 i
    · obtain ⟨j,hj,hh⟩ := ih h
      exact ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)),hh⟩
    have hx : good t b d w.1 w.2 g := by
      by_contra hn
      exact h ⟨g,by omega,hn⟩
    obtain ⟨i,hi,hb⟩ := hf
    have he : i = g+1 := by
      by_contra hn
      exact h ⟨i,by omega,hb⟩
    subst i
    rw [good,Merge.transition,Merge.intended_next] at hb
    have hs := Radius.shrink (by decide : 0 < 42) hd hx
    exact ⟨g,Finset.mem_range.mpr (by omega),ha,hs,hs,hb⟩

theorem inactive :
    ((μ).prod ν).real {w | ¬ActiveKey (secret w.1.1)} ≤ 1/2^630 := by
  have hp : HasLaw (fun w : Key × Inputs 1 => w.1.1) (uniform Secret) ((μ).prod ν) :=
    (measurePreserving_fst.comp measurePreserving_fst).hasLaw
  rw [hp.measureReal_eq (p := fun k => ¬ActiveKey (secret k)) ((Set.to_countable _).measurableSet)]
  exact Precise.inactive rows
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
