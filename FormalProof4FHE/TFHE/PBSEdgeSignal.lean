module
public import FormalProof4FHE.TFHE.PBSCoincideLater
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
/-- The sign sequence of the stock LUT has a jump every 1024 positions. -/
def delta (r m j : ℤ) := sign (j-(m+r)) - sign (j-r)

theorem eq (r m s n : ℤ)
    (h : ∀ i : Index, delta r m i.val = delta s n i.val) (j : ℤ) :
    delta r m j = delta s n j := by
  have he (x : ℤ) : sign (j-x) = sign j * sign ((position j).val-x) := by
    change sign (j-x) = sign j * sign (((j%1024).toNat:ℤ)-x)
    unfold sign
    split_ifs <;> norm_num <;> omega
  rw [delta,delta,he,he,he (n+s),he s,← mul_sub,← mul_sub]
  exact congrArg _ (h (position j))

theorem jump (x : ℤ) : sign x ≠ sign (x-1) ↔ x % 1024 = 0 := by
  unfold sign
  split_ifs <;> omega

theorem ends (r m j : ℤ) (hm : m % 1024 ≠ 0) :
    delta r m j ≠ delta r m (j-1) ↔
      (j-r) % 1024 = 0 ∨ (j-(m+r)) % 1024 = 0 := by
  rw [delta,delta,show j-1-(m+r)=j-(m+r)-1 by ring,
    show j-1-r=j-r-1 by ring,← jump,← jump]
  have h : sign (j-r) = sign (j-r-1) ∨ sign (j-(m+r)) = sign (j-(m+r)-1) := by
    by_contra! he
    rw [jump,jump] at he
    omega
  rcases h with h|h <;> simp [h]

theorem only_ends (r m j : ℤ) (h : delta r m j ≠ delta r m (j-1)) :
    (j-r) % 1024 = 0 ∨ (j-(m+r)) % 1024 = 0 := by
  rw [delta,delta,show j-1-(m+r)=j-(m+r)-1 by ring,show j-1-r=j-r-1 by ring] at h
  rw [←jump,←jump]
  exact or_iff_not_imp_left.mpr fun hv he => h (by rw [not_not.mp hv,he])

theorem orientation {r m s n : ℤ}
    (h : ∀ i : Index, delta r m i.val = delta s n i.val) :
    m % 1024 = 0 ∨ (m-n) % 1024 = 0 ∨ (m+n) % 1024 = 0 := by
  by_cases hm : m % 1024 = 0
  · exact Or.inl hm
  have h₁ := (ends r m r hm).mpr (Or.inl (by simp))
  have h₂ := (ends r m (m+r) hm).mpr (Or.inr (by simp))
  simp only [eq r m s n h] at h₁ h₂
  have h₃ := only_ends s n _ h₁
  have h₄ := only_ends s n _ h₂
  omega
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
