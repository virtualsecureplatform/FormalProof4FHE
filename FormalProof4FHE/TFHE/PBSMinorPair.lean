module
public import FormalProof4FHE.TFHE.PBSMinorUnit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber

def capped (d : Direction) := ∀ c, ∃ n : ℤ, |n| ≤ 4 ∧ coeff c d = (n:Z)

def splitPair (x y : Cipher) (d e : Direction) :=
  capped d ∧ capped e ∧ coeff x d = 2 ∧ coeff y d = 0 ∧ coeff x e = 0 ∧ coeff y e = 2

theorem cap (d e : Direction) (hd : tiny d) (he : tiny e)
    (a b : ℤ) (ha : |a| ≤ 2) (hb : |b| ≤ 2) : capped (lin a b d e) := by
  intro c
  obtain ⟨p,hp,hx⟩ := hd c
  obtain ⟨q,hq,hy⟩ := he c
  refine ⟨a*p+b*q,?_,by rw [lin_eval,hx,hy,Int.cast_add,Int.cast_mul,Int.cast_mul]⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hp (abs_nonneg _) (by decide))
    (mul_le_mul hb hq (abs_nonneg _) (by decide))).trans (by decide)

theorem factor (a b c : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hn : (c:Z) ≠ (a:Z) * (b:Z)) :
    ∃ u : ℤ, |u| ≤ 2 ∧ u * (c - a*b) = 2 := by
  have he : c - a*b ≠ 0 := by
    intro h
    apply hn
    rw [sub_eq_zero.mp h,Int.cast_mul]
  have hl : |c-a*b| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add hc (mul_le_mul ha hb (abs_nonneg _) (by decide))).trans (by decide)
  generalize c-a*b = z at *
  rw [abs_le] at hl
  obtain ⟨hu,hv⟩ := hl
  interval_cases z
  · exact ⟨-1,by decide,by decide⟩
  · exact ⟨-2,by decide,by decide⟩
  · exact (he rfl).elim
  · exact ⟨2,by decide,by decide⟩
  exact ⟨1,by decide,by decide⟩
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
