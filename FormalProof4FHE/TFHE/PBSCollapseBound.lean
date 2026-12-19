module
public import FormalProof4FHE.TFHE.PBSCollapseAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Collapse
open Triple.Dormant
open scoped Classical
variable {X : Type} [Fintype X]

theorem image_le (p : X → Prop) (g : X → ℕ) {n : ℕ}
    (hb : ∀ i, p i → g i < n)
    (hi : ∀ i j, p i → p j → g i = g j → i = j) :
    (∑ z, flag (p z)) ≤ (n:ℝ) := by
  simp only [flag,Finset.sum_boole]
  have h : (Finset.univ.filter p).card ≤ (Finset.range n).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · exact fun i h => Finset.mem_range.mpr (hb _ (Finset.mem_filter.mp h).2)
    exact fun i h j h' he =>
      hi _ _ (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2 he
  rw [Finset.card_range] at h
  exact_mod_cast h

variable {N : ℕ} [NeZero N]
abbrev Key (N : ℕ) := Equiv.Perm (Fin N)

def half (x : Fin N) : Fin N := ⟨x.val/2,by omega⟩
def advance (s : Key N) (x : Fin N) := s.symm (half (s x))
def event (s : Key N) (x : Fin N) := s x = 0
def anyState (_ : Key N) (_ : Fin N) := True

theorem fixed (x : Fin N) : half x = x ↔ x = 0 := by
  simp only [Fin.ext_iff,half,Fin.val_zero]
  omega

omit [NeZero N] in
theorem small (y : Fin N) : (∑ x : Fin N, flag (half x = y)) ≤ 2 := by
  refine (image_le _ (fun x => x.val % 2) (n := 2)
    (fun _ _ => Nat.mod_lt _ (by decide)) ?_).trans_eq (by norm_num)
  intro i j hi hj he
  rw [Fin.ext_iff,half] at hi hj
  change i.val / 2 = y.val at hi
  change j.val / 2 = y.val at hj
  exact Fin.ext (by omega)

omit [NeZero N] in
theorem degree (s : Key N) (y : Fin N) :
    (∑ x, flag (advance s x = y)) ≤ 2 := by
  refine le_trans ?_ (small (s y))
  exact le_of_eq (Fintype.sum_equiv s _ _ fun x => by rw [advance,Equiv.symm_apply_eq])

theorem random (x y : Fin N) :
    (𝔼 s : Key N, flag (advance s x = y)) = (1:ℝ)/N := by
  have he : (𝔼 z : Fin N, flag (half z = z)) = (1:ℝ)/Fintype.card (Fin N) := by
    simp only [fixed]
    exact atom 0
  simpa only [advance,Equiv.symm_apply_eq,Fintype.card_fin] using flat half he x y

theorem rare (x : Fin N) :
    (𝔼 s : Key N, flag (event s x)) = (1:ℝ)/N := by
  simpa only [event,Fintype.card_fin] using
    (image x (fun z => flag (z = 0))).trans (atom _)
end Circuit.Collapse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
