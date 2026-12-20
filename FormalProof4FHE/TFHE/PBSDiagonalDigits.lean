module
public import FormalProof4FHE.TFHE.PBSExpansionTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Diagonal
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
/-- Equal label sums for the loop and a second edge. The
parity of the current digit of the doubled word only needs the
lower digits of the other word. The sign breaks the remaining tie. -/
def agree (a b c d : ℤ) :=
  (-2 ≤ a ∧ a < 2) ∧ (-2 ≤ b ∧ b < 2) ∧
  (-2 ≤ c ∧ c < 2) ∧ (-2 ≤ d ∧ d < 2) ∧
  (0 < a ↔ 0 < c) ∧
  (a+b) % 2 = (c+d) % 2 ∧
  (Rectangle.high a + Rectangle.high b) % 2 = (Rectangle.high c + Rectangle.high d) % 2

def delta (a b c d : ℤ) := 2*(a-c)-(b-d)

theorem digit {a b c d : ℤ} (h : agree a b c d) (hm : delta a b c d % 4 = 0) :
    a = c ∧ b = d := by
  unfold agree Rectangle.high at h
  unfold delta at hm
  omega

theorem digits (n : ℕ) (a b c d : Fin n → ℤ) (k : ℤ)
    (hs : ∀ r, agree (a r) (b r) (c r) (d r))
    (hm : ∑ r, delta (a r) (b r) (c r) (d r) * 4^r.val = 4^n*k) :
    ∀ r, a r = c r ∧ b r = d r := by
  induction n with
  | zero => exact fun r => Fin.elim0 r
  | succ n ih =>
    let f (i : Fin (n+1)) := delta (a i) (b i) (c i) (d i)
    change ∑ i, f i * 4^i.val = 4^(n+1)*k at hm
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,pow_succ] at hm
    have hh : (∑ i : Fin n, f i.succ * 4^i.succ.val) =
        (∑ i : Fin n, f i.succ * 4^i.val)*4 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ,pow_succ,mul_assoc]
    rw [hh,show (4:ℤ)^n * 4 * k = 4^n*k*4 by ring] at hm
    have he := digit (hs 0) (show f 0 % 4 = 0 by omega)
    have hz : f 0 = 0 := by simp only [f,he.1,he.2,delta];ring
    have ht : (∑ i : Fin n, f i.succ * 4^i.val) = 4^n*k := by omega
    exact fun r => Fin.cases he (ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => c i.succ) (fun i => d i.succ) (fun i => hs i.succ) ht) r

def signs (a : ℤ) (i : Fin 7) := decide (0 < signedDigit 2 7 a i)

theorem same {a b c d : ℤ} (ht : Rectangle.tag a + Rectangle.tag b = Rectangle.tag c + Rectangle.tag d)
    (hs : signs a = signs c) (i : Fin 7) :
    agree (signedDigit 2 7 a i) (signedDigit 2 7 b i)
      (signedDigit 2 7 c i) (signedDigit 2 7 d i) := by
  refine ⟨digit_interval a i,digit_interval b i,digit_interval c i,digit_interval d i,?_,?_,?_⟩
  · simpa only [signs,decide_eq_decide] using congrFun hs i
  · have he := congrFun (congrFun ht i) false
    simp only [Rectangle.tag,Rectangle.bit,Pi.add_apply,Bool.false_eq_true,↓reduceIte] at he
    rw [←Int.cast_add,←Int.cast_add,ZMod.intCast_eq_intCast_iff] at he
    simpa only [Int.ModEq,Nat.cast_ofNat] using he
  have he := congrFun (congrFun ht i) true
  simp only [Rectangle.tag,Rectangle.bit,Pi.add_apply,↓reduceIte] at he
  rw [←Int.cast_add,←Int.cast_add,ZMod.intCast_eq_intCast_iff] at he
  simpa only [Int.ModEq,Nat.cast_ofNat] using he
end Circuit.Diagonal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
