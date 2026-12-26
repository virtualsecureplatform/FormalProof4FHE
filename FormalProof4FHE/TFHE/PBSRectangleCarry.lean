module
public import FormalProof4FHE.TFHE.PBSRectangleParity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
/-- A signed base-four expansion cannot carry through a zero residue
when each digit has magnitude less than four. The top digit is even. -/
theorem carries (n : ℕ) (f : Fin (n+1) → ℤ) (k : ℤ)
    (hf : ∀ i, -3 ≤ f i ∧ f i ≤ 3)
    (he : ∑ i, f i * 4^i.val = 2*4^n*k) :
    ∀ i, if i.val = n then f i % 2 = 0 else f i = 0 := by
  induction n with
  | zero =>
    intro i
    fin_cases i
    simp at he ⊢
    omega
  | succ n ih =>
    let g (i : Fin (n+1)) := f i.succ
    rw [Fin.sum_univ_succ] at he
    have hs : (∑ i : Fin (n+1), f i.succ * (4:ℤ)^i.succ.val) =
        (∑ i, g i * 4^i.val)*4 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ,pow_succ,mul_assoc]
    rw [hs,Fin.val_zero,pow_zero,mul_one,pow_succ,
      show 2*((4:ℤ)^n*4)*k = 2*4^n*k*4 by ring] at he
    have hh := hf 0
    have h₀ : f 0 = 0 := by omega
    have ht : ∑ i, g i * 4^i.val = 2*4^n*k := by omega
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h₀
    simpa only [Fin.val_succ,Nat.succ_inj,g] using ih g (fun j => hf j.succ) ht j

def diff (a b c d : ℤ) (r : Fin 7) :=
  alternating (signedDigit 2 7 a r) (signedDigit 2 7 b r)
    (signedDigit 2 7 c r) (signedDigit 2 7 d r)

theorem digit_bound (a b c d : ℤ) (r : Fin 7) :
    -3 ≤ diff a b c d r / 2 ∧ diff a b c d r / 2 ≤ 3 := by
  have ha := digit_interval a r
  have hb := digit_interval b r
  have hc := digit_interval c r
  have hd := digit_interval d r
  unfold diff alternating
  omega

theorem expanded (a b c d : ℤ) (h : tag a - tag b - tag c + tag d = 0) :
    alternating (expandedWord a 2 7) (expandedWord b 2 7)
        (expandedWord c 2 7) (expandedWord d 2 7) =
      (∑ r, (diff a b c d r / 2) * 4^r.val) * 524288 := by
  simp only [alternating,← signedDigit_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  have he : diff a b c d r % 2 = 0 := (even_of_tag a b c d h r).1
  have hh : diff a b c d r = diff a b c d r / 2 * 2 := by omega
  rw [←sub_mul,←sub_mul,←add_mul]
  change diff a b c d r * Words.gadget 2 7 r = _
  conv_lhs => rw [hh]
  norm_num [Words.gadget]
  ring
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
