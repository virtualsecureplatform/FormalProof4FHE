module
public import FormalProof4FHE.TFHE.PBSBeyondPrices
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Peak
open Triple.Dormant

/-- The multiplicity cannot increase on moving farther from c/2.
The doubled center c accommodates even and odd window sizes. -/
def centered (c : ℤ) (f : ℤ → ℕ) :=
  ∀ x y : ℤ, max (2*x-c) (c-2*x) ≤ max (2*y-c) (c-2*y) → f y ≤ f x

theorem symmetry {c : ℤ} {f : ℤ → ℕ} (h : centered c f) (x : ℤ) :
    f (c-x) = f x :=
  le_antisymm (h _ _ (by omega)) (h _ _ (by omega))

theorem centered_of_step (c : ℤ) (f : ℤ → ℕ)
    (hs : ∀ x, f (c-x) = f x)
    (hu : ∀ x : ℤ, 2*x < c → f x ≤ f (x+1)) : centered c f := by
  have mono (x y : ℤ) (hxy : y ≤ x) (hx : 2*x ≤ c) : f y ≤ f x := by
    obtain ⟨n,rfl⟩ := Int.le.dest hxy
    clear hxy
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      exact (ih (by omega)).trans (hu _ (by omega))
  intro x y he
  by_cases hx : 2*x ≤ c <;> by_cases hy : 2*y ≤ c
  · exact mono x y (by omega) hx
  · rw [←hs y]
    exact mono x (c-y) (by omega) hx
  · rw [←hs x]
    exact mono (c-x) y (by omega) (by omega)
  rw [←hs x,←hs y]
  exact mono (c-x) (c-y) (by omega) (by omega)

def window (r : ℕ) (f : ℤ → ℕ) (x : ℤ) :=
  ∑ i : Fin (r+1), f (x - i.val)

theorem reflect (r : ℕ) {c : ℤ} {f : ℤ → ℕ} (h : centered c f) (x : ℤ) :
    window r f (c+r-x) = window r f x := by
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  change f (c+r-x-i.val) = f (x-i.rev.val)
  rw [←symmetry h (x-i.rev.val)]
  congr 1
  simp only [Fin.rev]
  omega
end Circuit.Peak
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
