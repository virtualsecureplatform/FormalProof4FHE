module
public import FormalProof4FHE.TFHE.PBSMinorColumns
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Minor
open Double Triple.Dormant Fiber

def lin (a b : Z) (d e : Direction) := History.adjust (History.adjust 0 d a) e b

theorem lin_eval (x : Cipher) (a b : Z) (d e : Direction) :
    coeff x (lin a b d e) = a*coeff x d + b*coeff x e := by
  rw [lin,History.linear,History.linear,zero,zero_add]

theorem neg_eval (x : Cipher) (d : Direction) : coeff x (-d) = -coeff x d := by
  have he : -d = History.adjust 0 d (-1) := by funext i r j;simp [History.adjust]
  rw [he,History.linear,zero,neg_one_mul,zero_add]

theorem tiny_neg {d : Direction} (h : tiny d) : tiny (-d) := by
  intro c
  obtain ⟨n,hn,he⟩ := h c
  exact ⟨-n,by rwa [abs_neg],by rw [neg_eval,he,Int.cast_neg]⟩

theorem unit (x : Cipher) (hx : active x) :
    ∃ d, tiny d ∧ coeff x d = 1 := by
  have ha : ∃ d, tiny d ∧ coeff x d ≠ 0 := by
    by_contra! hn
    obtain ⟨d,_,hd⟩ := available x hx
    exact one_ne_zero (hd.symm.trans (determine (coeff x) (History.linear x) hn d))
  obtain ⟨d,h,hd⟩ := ha
  obtain ⟨n,hn,he⟩ := h x
  rw [abs_le] at hn
  obtain ⟨hl,hu⟩ := hn
  interval_cases n
  · exact ⟨-d,tiny_neg h,by rw [neg_eval,he,Int.cast_neg,Int.cast_one,neg_neg]⟩
  · exact (hd (by rw [he,Int.cast_zero])).elim
  exact ⟨d,h,by rw [he,Int.cast_one]⟩

def multiple (x y : Cipher) := coeff y = coeff x ∨ coeff y = -coeff x

theorem proportional {x y : Cipher} (hy : active y) (a : ℤ) (ha : |a| ≤ 1)
    (h : ∀ d, tiny d → coeff y d = (a:Z) * coeff x d) : multiple x y := by
  have he (d : Direction) : coeff y d = (a:Z)*coeff x d := by
    apply sub_eq_zero.mp
    apply determine (fun e => coeff y e - (a:Z) * coeff x e) _ _ d
    · intro u v w
      rw [History.linear, History.linear]
      ring
    exact fun e he => sub_eq_zero.mpr (h e he)
  rw [abs_le] at ha
  obtain ⟨hl,hu⟩ := ha
  interval_cases a
  · exact Or.inr (funext fun d => by rw [he,Pi.neg_apply,Int.cast_neg,Int.cast_one,neg_one_mul])
  · obtain ⟨d,_,hd⟩ := unit y hy
    exact False.elim (one_ne_zero (hd.symm.trans (by rw [he,Int.cast_zero,zero_mul])))
  exact Or.inl (funext fun d => by rw [he,Int.cast_one,one_mul])
end Circuit.Minor
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
