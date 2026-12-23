module
public import FormalProof4FHE.TFHE.PBSWindowConverse
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
/-- Only endpoints of dyadic intervals with a fixed number of
subintervals per octave are needed. -/
def point (a k r : ℕ) := r * (a*2^k)

theorem endpoint {L p a g : ℕ} (hl : p*a < g) (hu : g ≤ p*(a*2^L)) :
    ∃ k < L, ∃ r, p < r ∧ r ≤ p+p ∧
      g ≤ point a k r ∧ p*point a k r ≤ (p+1)*g := by
  induction L with
  | zero => simp only [pow_zero,mul_one] at hu; omega
  | succ L ih =>
    by_cases h : g ≤ p*(a*2^L)
    · obtain ⟨k,hk,hr⟩ := ih h
      exact ⟨k,by omega,hr⟩
    let q := a*2^L
    have h₀ : p*q < g := Nat.lt_of_not_ge h
    have h₁ : g ≤ (p+p)*q := by
      rw [pow_succ,←mul_assoc,←mul_assoc,mul_two] at hu
      rw [add_mul,show p*q = p*a*2^L by rw [mul_assoc]]
      exact hu
    have hq : 0 < q := Nat.pos_of_ne_zero fun he => by simp [he] at h₀ h₁;omega
    let r := (g-1)/q
    have hr : p ≤ r := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hr' : r < p+p := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    have hr₀ : r*q ≤ g-1 := Nat.div_mul_le_self _ _
    have hr₁ : g-1 < (r+1)*q :=
      (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self r)
    refine ⟨L,by omega,r+1,by omega,by omega,show g ≤ (r+1)*q by omega,?_⟩
    change p*((r+1)*q) ≤ _
    rw [add_mul,one_mul,mul_add,add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) h₀.le

theorem schedule {g p a : ℕ} (hp : p*a = 4096) (hl : 4096 < g) (hu : g ≤ 2^40) :
    ∃ k < 28, ∃ r, p < r ∧ r ≤ p+p ∧
      g ≤ point a k r ∧ p*point a k r ≤ (p+1)*g := by
  exact endpoint (by omega) (by rw [←mul_assoc,hp];omega)
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
