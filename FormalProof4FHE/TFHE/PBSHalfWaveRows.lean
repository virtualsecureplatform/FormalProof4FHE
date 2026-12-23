module
public import FormalProof4FHE.TFHE.PBSHalfWaveParity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.HalfWave
open Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical

/-- Thirteen switching requests. The first takes twelve suffix
coordinates. Each later request takes one of them, with a shared
thirteenth digit in just the first two of those later requests. -/
def takes (j : Fin 13) (i : Suffix) :=
  if j = 0 then decide (i.val < 12) else
    decide (i.val + 1 = j.val ∨ i.val = 12 ∧ j.val ≤ 2)

def slotAt (i : Suffix) : Option Index := some (Native.rear i)

theorem slot_inj : Function.Injective slotAt := by
  intro i j h
  simp only [slotAt,Option.some.injEq,Native.rear,Fin.ext_iff,add_right_inj] at h
  exact Fin.ext h

def word (j : Fin 13) (a : Option Index) : High :=
  if ∃ i : Suffix, slotAt i = a ∧ takes j i then BitVec.ofNat 32 262144 else 0

def tape : Log 13 Cipher := word

theorem digit_at (j : Fin 13) (i : Suffix) (r : Fin stock.ksRows) :
    Direct.digit i r (tape j) = if takes j i ∧ r.val = 0 then 1 else 0 := by
  have he : (∃ k, slotAt k = slotAt i ∧ takes j k) ↔ takes j i := by
    simp only [slot_inj.eq_iff,exists_eq_left]
  change ksDigit stock ((word j (slotAt i)).toNat : ℤ) r = _
  rw [word]
  by_cases h : takes j i
  · rw [ite_eq_left (he.mpr h)]
    have hu : ∀ r : Fin stock.ksRows, ksDigit stock 262144 r = if r.val = 0 then 1 else 0 :=
      by decide +kernel
    simp only [h,true_and]
    exact hu r
  rw [ite_eq_right (mt he.mp h),ite_eq_right (fun a => h a.1)]
  exact (by decide +kernel : ∀ r : Fin stock.ksRows, ksDigit stock 0 r = 0) r
end Circuit.HalfWave
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
