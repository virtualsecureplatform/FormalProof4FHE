module
public import FormalProof4FHE.TFHE.PBSSpectralMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Spectral
open Triple.Dormant
set_option exponentiation.threshold 1024
variable (z : Family)

def field (R : RingTape) : Family := fun i r j =>
  Fourier.signed (((R i r j).val:ℤ) + z i r j)

def exponent (R : RingTape) := ∑ i, ∑ r, ∑ j, term (z i r j) (R i r j)

theorem exponent_eq (R : RingTape) : exponent z R = squares (field z R)/2^62/32 := by
  simp only [exponent,term,squares,field,←Finset.sum_div]

theorem blocks {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (f : I → J → K → X → ℝ) (b : ℝ)
    (h : ∀ i j k, (𝔼 x, Real.exp (f i j k x)) ≤ Real.exp b) :
    (𝔼 R : I → J → K → X, Real.exp (∑ i, ∑ j, ∑ k, f i j k (R i j k))) ≤
      Real.exp (Fintype.card I * (Fintype.card J * (Fintype.card K * b))) := by
  have one (i : I) (j : J) :
      (𝔼 v : K → X, Real.exp (∑ k, f i j k (v k))) ≤ Real.exp (Fintype.card K * b) :=
    exp_product (ι := K) (α := X) (b := b) (f i j) (h i j)
  have two (i : I) :
      (𝔼 v : J → K → X, Real.exp (∑ j, ∑ k, f i j k (v j k))) ≤
       Real.exp (Fintype.card J * (Fintype.card K * b)) :=
    exp_product (ι := J) (α := K → X) (b := Fintype.card K * b)
      (fun j v => ∑ k, f i j k (v k)) (one i)
  exact exp_product (ι := I) (α := J → K → X) (b := Fintype.card J * (Fintype.card K * b))
    (fun i v => ∑ j, ∑ k, f i j k (v j k)) two

theorem average : (𝔼 R, Real.exp (exponent z R)) ≤ Real.exp (3870720*premium) := by
  have h : Fintype.card RoundIdx * (Fintype.card (Row stock) * (Fintype.card Index * premium)) =
      3870720*premium := by
    rw [show Fintype.card RoundIdx = 630 from Fintype.card_fin _,
      show Fintype.card (Row stock) = 6 by norm_num [Row,stock,tfhepp],
      show Fintype.card Index = 1024 from Fintype.card_fin _]
    push_cast
    ring
  rw [← h]
  unfold exponent
  exact blocks (fun i r j => term (z i r j)) premium (fun _ _ _ => word_bound _)

/-- All rows of the primitive ring mask table, after any fixed
word translations. This bound does not refer to an evaluation history. -/
theorem table :
    (𝔼 R, flag (maskCap < squares (field z R))) ≤ 1/2^896 := by
  apply exp_tail _ (b := 1330560/32) (average z)
  · intro R h
    rw [exponent_eq]
    unfold maskCap at h
    linarith only [h]
  norm_num [premium]
  linarith only [Real.log_two_lt_d9]
end Circuit.Spectral
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
