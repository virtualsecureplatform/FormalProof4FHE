module
public import FormalProof4FHE.TFHE.PBSProfileRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
set_option exponentiation.threshold 1024
variable {n d a b : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)
    (os : List Op)

/-- Unnormalized over all G gates, with the original frequency of each
intended input pair. No conditional probability is requested. -/
def condition (a b : ℕ) :=
  switchPairs bits t rows os ≤ (os.length:ℝ) * 2^a ∧
  anglePairs bits t rows os ≤ (os.length:ℝ) * 2^b

theorem scale {m : ℕ} {z : ℝ} (h : z ≤ (m:ℝ) * 2^a) :
    z * 2^(2*42) ≤ m * 2^(a+84) := by
  rw [pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem certified (hd : 42 ≤ d) (he : d ≤ 256)
    (ha : Address.bill d ≤ 1/2^(a+84)) (hb : Dense.bill d ≤ 1/2^(b+84))
    (h : condition bits t rows os a b) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^40) := by
  by_cases hn : os = []
  · subst os
    have hh : Set.ofPred (Tilt.failure bits t d []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_,hh,_⟩ => Nat.not_lt_zero _ hh
    simp [hh]
  have hm := List.length_pos_iff.mpr hn
  refine (reduction bits t rows os hd he).trans ((add_le_add_right
    (paired (c := 42) bits t rows os ha hb (scale h.1) (scale h.2)) _).trans ?_)
  have hu := room_le os.length hm
  unfold room at hu
  linarith only [hu,Nat.cast_nonneg (α := ℝ) os.length]

theorem joint42 (h : condition bits t rows os 34 39) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤
      os.length * (1/2^40) :=
  certified bits t rows os (by decide) (by decide) Address.bill42 Dense.bill42 h

theorem joint44 (h : condition bits t rows os 42 29) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 44 os)) ≤
      os.length * (1/2^40) :=
  certified bits t rows os (by decide) (by decide) Address.bill44 Dense.bill44 h

theorem joint46 (h : condition bits t rows os 49 19) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 46 os)) ≤
      os.length * (1/2^40) :=
  certified bits t rows os (by decide) (by decide) Address.bill46 Dense.bill46 h

theorem joint48 (h : condition bits t rows os 56 11) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 48 os)) ≤
      os.length * (1/2^40) :=
  certified bits t rows os (by decide) (by decide) Address.bill48 Dense.bill48 h
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
