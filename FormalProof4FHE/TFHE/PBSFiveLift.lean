module
public import FormalProof4FHE.TFHE.PBSFiveSpan
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

/-- Index the 64 ways in which the three preceding switched outputs
can have odd coefficients modulo eight. -/
abbrev Choice := Fin 4 × Fin 4 × Fin 4
def oddRep (j : Fin 4) : ℤ := 2*j.val+1
def high (j : Fin 4) : ℕ := if j = 1 ∨ j = 2 then 1 else 0
def numHigh (q : Choice) := high q.1 + high q.2.1 + high q.2.2
def mult (q : Choice) : ℤ := if numHigh q = 3 then 3 else 1
def adjusted (q : Choice) (j : Fin 4) : ℤ :=
  if numHigh q = 2 then (oddRep j + 2) % 4 - 2
  else (mult q * oddRep j + 4) % 8 - 4

def combo (q : Choice) (x y z w : ℤ) :=
  mult q * w - (adjusted q q.1*x + adjusted q q.2.1*y + adjusted q q.2.2*z)

theorem adjusts (q : Choice) (j : Fin 4) : |adjusted q j| ≤ 3 := by
  rw [abs_le]
  unfold adjusted mult oddRep
  split_ifs <;> omega

theorem weight (q : Choice) : 0 < mult q ∧ mult q ≤ 3 := by
  unfold mult
  split <;> decide

theorem combo_linear (q : Choice) (x y z w X Y Z W : ℤ) :
    combo q (x + X) (y + Y) (z + Z) (w + W) =
      combo q x y z w + combo q X Y Z W := by unfold combo; ring

theorem combo_mul (q : Choice) (x y z w t : ℤ) :
    combo q (x*t) (y*t) (z*t) (w*t) = combo q x y z w * t := by unfold combo; ring

theorem combo_bound (q : Choice) {x y z w n : ℤ}
    (hx : |x| ≤ n) (hy : |y| ≤ n) (hz : |z| ≤ n) (hw : |w| ≤ n) :
    |combo q x y z w| ≤ 12*n := by
  have hh (a b : ℤ) (ha : |a| ≤ 3) (hb : |b| ≤ n) : |a*b| ≤ 3*n := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have ht := weight q
  have h₁ := abs_le.mp (hh _ _ (adjusts q q.1) hx)
  have h₂ := abs_le.mp (hh _ _ (adjusts q q.2.1) hy)
  have h₃ := abs_le.mp (hh _ _ (adjusts q q.2.2) hz)
  have h₄ := abs_le.mp (hh (mult q) _ (by rw [abs_of_pos ht.1];exact ht.2) hw)
  unfold combo
  rw [abs_le];omega

def unitSign (j : Fin 3) : ℤ := (j.val:ℤ)-1

/- For each slot the four signed incidences are in {-1,0,1}.
When two of the coefficients have absolute representative three,
reducing to balanced representatives modulo four removes the possible
carry of eight. With three such coefficients multiply the equation by
three first. All other cases already have magnitude less than eight. -/
set_option maxHeartbeats 4000000 in
theorem slot_check :
    ∀ q : Choice, ∀ i j k l : Fin 3,
      (unitSign l - (oddRep q.1 * unitSign i + oddRep q.2.1 * unitSign j +
        oddRep q.2.2 * unitSign k)) % 8 = 0 →
      combo q (unitSign i) (unitSign j) (unitSign k) (unitSign l) = 0 := by
  decide +kernel

theorem slot_lift (q : Choice) (x y z w : ℤ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hw : |w| ≤ 1)
    (h : (w:Oct) = (oddRep q.1:Oct) * x + (oddRep q.2.1:Oct) * y + (oddRep q.2.2:Oct) * z) :
    combo q x y z w = 0 := by
  have hs (a : ℤ) (ha : |a| ≤ 1) : ∃ j : Fin 3, a = unitSign j := by
    rw [abs_le] at ha
    refine ⟨⟨(a+1).toNat,by omega⟩,?_⟩
    change a = ((a+1).toNat:ℤ)-1
    omega
  obtain ⟨i,rfl⟩ := hs x hx
  obtain ⟨j,rfl⟩ := hs y hy
  obtain ⟨k,rfl⟩ := hs z hz
  obtain ⟨l,rfl⟩ := hs w hw
  apply slot_check
  rw [← Int.dvd_iff_emod_eq_zero]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
  push_cast
  exact sub_eq_zero.mpr h

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
