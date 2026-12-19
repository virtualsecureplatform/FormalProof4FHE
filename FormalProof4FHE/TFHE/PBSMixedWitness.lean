module
public import FormalProof4FHE.TFHE.PBSMixedBoth
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
set_option exponentiation.threshold 8192
/-- A certificate states what the two reference averages pay.
Its use in a circuit is independent of how the bound was proved. -/
def witness (d e : ℕ) : Prop :=
  (∀ (rows : RowLaws stock) (t : Twiddles) (i j : Bool),
    (𝔼 p, (Merge.keys rows).real (Set.ofPred (Paired.reject t i j d p))) ≤ 1/2^e) ∧
  (∀ (rows : RowLaws stock) (t : Twiddles) (i : Bool),
    (𝔼 z, (Merge.keys rows).real (Set.ofPred (Paired.reject t i i d (z,z)))) ≤ 1/2^e)

def sufficient (q : Dyadic.Rate) (n d e k : ℕ) : Bool :=
  let v := RMS.gap q n d - k*logTwoUpper
  decide (n ≤ 222 ∧ 0 ≤ v ∧
    1/2^2075 + (1/2^236 + 511*((2:ℚ)/Tilt.lower k v + 1/2^n)) ≤ 1/2^e)

theorem verified_cost (q : Dyadic.Rate) (n d e k : ℕ) (h : sufficient q n d e k) :
    n ≤ 222 ∧ combinedRisk d q n ≤ 1/2^e := by
  obtain ⟨hn,hp,hq⟩ := of_decide_eq_true h
  refine ⟨hn,?_⟩
  have hh := RMS.lower_bound q n d k _ hp rfl
  have ht := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at ht hh
  unfold combinedRisk RMS.bill
  refine le_trans ?_ ht
  gcongr

theorem verified (q : Dyadic.Rate) (n d e k : ℕ) (h : sufficient q n d e k) :
    witness d e := by
  obtain ⟨hn,hb⟩ := verified_cost q n d e k h
  exact ⟨fun rows t i j => (pair_reference rows t i j d q n hn).trans hb,
    fun rows t i => (self_reference rows t i d q n hn).trans hb⟩

theorem at42 : witness 42 197 := verified RMS.use42 213 _ _ 207 (by decide +kernel)
theorem at44 : witness 44 177 := verified RMS.use44 193 _ _ 187 (by decide +kernel)
theorem at46 : witness 46 159 := verified RMS.use46 175 _ _ 169 (by decide +kernel)
theorem at48 : witness 48 143 := verified RMS.use48 160 _ _ 153 (by decide +kernel)
theorem at55 : witness 55 102 := verified RMS.use55 119 _ _ 112 (by decide +kernel)
theorem at64 : witness 64 68 := verified RMS.use64 85 _ _ 78 (by decide +kernel)
theorem at67 : witness 67 60 := verified RMS.use67 77 _ _ 70 (by decide +kernel)
theorem at69 : witness 69 55 := verified RMS.use69 72 _ _ 65 (by decide +kernel)
theorem at70 : witness 70 53 := verified RMS.use70 70 _ _ 63 (by decide +kernel)
theorem at71 : witness 71 50 := verified RMS.use71 68 _ _ 60 (by decide +kernel)
theorem at72 : witness 72 48 := verified RMS.use72 66 _ _ 58 (by decide +kernel)
theorem at73 : witness 73 46 := verified RMS.use73 64 _ _ 56 (by decide +kernel)
theorem at74 : witness 74 44 := verified RMS.use74 62 _ _ 54 (by decide +kernel)
theorem at75 : witness 75 43 := verified RMS.use75 60 _ _ 53 (by decide +kernel)
theorem at76 : witness 76 41 := verified RMS.use76 59 _ _ 51 (by decide +kernel)
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
