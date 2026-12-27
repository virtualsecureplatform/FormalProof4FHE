import FormalProof4FHE.LWE.GSWOneCircularColumnEnergyMoments

/-! # Adaptive choice of columns after an arbitrary label -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ColumnEnergy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open NativeHints (penalty)
open Sketch.Rectangle (mix rawResponse)
open SpareColumns (Limited Plan Valid piece pieces report reject)
open ProjectedEvents (bill)
open FreeColumns (trial low middle)
open SpareEvents (changeAt costAt slack)
open Sketch (fill)
open AdditiveColumns (energy atShift)

/-! ## Total mass of the disjoint record tests -/

section

variable (k : ℕ)

local notation "Obs" => HelperEntropy.Observation k

local notation "Card" => count k

local notation "W" => width k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "sets" d:arg => Limited (count k) d

variable {h : ℕ}

variable {d : ℕ} {J : Type}

theorem square_sum {S : Type} [Fintype S] (f : S → ℝ) :
    (∑ s, f s)^2 ≤ (Fintype.card S : ℝ) * ∑ s, (f s)^2 := by
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : S ↦ (1:ℝ)) f

theorem square_total {S : Type} [Fintype S] (x : ℝ) (f : S → ℝ) :
    (x + ∑ s, f s)^2 ≤ ((Fintype.card S : ℝ)+1) * (x^2 + ∑ s, (f s)^2) := by
  have ht := square_sum (fun s : Option S ↦ s.elim x f)
  simpa [Fintype.sum_option] using ht

variable (A : Plan k J d h)

theorem tally (X : Obs) :
    (∑ I, ∑ a, ac (report k A I a) X) = ((Card * W : ℕ) : ℝ) := by
  have he (I : sets d) : (∑ a, ac (report k A I a) X) =
      if A.full (A.read X) = I then ((Card * W : ℕ) : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases hf : A.full (A.read X) = I <;>
      simp [SpareColumns.reported,hf,Fintype.card_prod]
  simp [he]

theorem mass_bound (F : Raw) :
    (∑ I, (idealScore (piece k A F I) + ∑ a, idealScore (report k A I a))) ≤
      1 + ((Card * W : ℕ) : ℝ) := by
  simp only [UniformCover.average,← Finset.expect_sum_comm,← Finset.expect_add_distrib]
  refine Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_
  rw [Finset.sum_add_distrib,← pieces,tally]
  exact add_le_add (by rw [← ENNReal.toReal_one]
                       exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one) le_rfl

end

/-! ## Combining the retained-column errors -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "sets" d:arg => Limited (count k) d
local notation "flags" h:arg => (Fin (count k) × Fin (width k)) × Option (Limited (dimension k) h)

variable {h : ℕ}

variable {d : ℕ} {J : Type}
local notation "iflags" h:arg => Fintype.card ((Fin (count k) × Fin (width k)) ×
  Option (Limited (dimension k) h))

local notation "tests" h:arg => (flags h) → HelperEntropy.Observation k → ProbComp Bool

local notation "cost" d:arg => 8 * ((2:ℝ)^scale k)^d
local notation "amount" h:arg => ((iflags h : ℝ) + 1)
local notation "choices" d:arg => (Fintype.card (Limited (count k) d) : ℝ)
local notation "digits" => ((count k * width k : ℕ) : ℝ)

theorem each (hk : 1 ≤ k) (I : sets d) (F : Raw) (V : phaseOf) (H : tests h) :
    (∑ s, costAt k I s (V s) F H ^ 2) ≤
      amount h * ((cost d) * (idealScore F + ∑ a, idealScore (H a))) := by
  refine (Finset.sum_le_sum (fun s _ ↦
    square_total (changeAt k I.val s (V s) F) (fun a ↦ changeAt k I.val s (V s) (H a)))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_comm (f := fun s a ↦
    changeAt k I.val s (V s) (H a) ^ 2),mul_add (cost d),Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add (retained_bound k hk I F V)
    (Finset.sum_le_sum fun a _ ↦ retained_bound k hk I (H a) V)) (by positivity)

/-- Only the numbers of choices of columns and row sets enter this bound.
The range of the record can be arbitrarily large. -/
noncomputable def allowance (d h : ℕ) :=
  choices d * (amount h * ((cost d) * (1+digits)))

theorem square_error (hk : 1 ≤ k) (A : Plan k J d h) (F : Raw) (V : phaseOf) :
    (∑ s, slack k A s (V s) F ^ 2) ≤ allowance k d h := by
  refine (Finset.sum_le_sum fun s _ ↦ square_sum
    (fun I ↦ costAt k I s (V s) (piece k A F I) (report k A I))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm,allowance]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum
    fun I _ ↦ each k hk I (piece k A F I) V (report k A I)).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mass_bound k A F)
    (by positivity)) (by positivity)

open SpareEvents (overrun)

theorem pair_square (a b : ℝ) : (a + b)^2 ≤ 2*(a^2 + b^2) := by
  nlinarith [sq_nonneg (a - b)]

theorem square_overrun [Fintype J] (hk : 1 ≤ k) (A : Plan k J d h) (F : Raw)
    (ha : Valid k A F) (V : phaseOf) :
    (∑ s, overrun k F (fun X ↦ A.spare (A.read X)) s (V s) ^ 2) ≤
      4 * allowance k d h := by
  let u s := slack k A s (V s) F
  let w s := slack k A s (V s) (reject k F)
  have he (s : Ks) : overrun k F (fun X ↦ A.spare (A.read X)) s (V s) ^ 2 ≤
      2*(u s ^ 2 + w s ^ 2) := by
    have ht : overrun k F (fun X ↦ A.spare (A.read X)) s (V s) ≤ u s + w s :=
      max_le (add_nonneg (SpareEvents.slack_nonneg k A _ _ _)
        (SpareEvents.slack_nonneg k A _ _ _))
        (sub_le_iff_le_add'.mpr (SpareEvents.point k A F ha s (V s)))
    refine (pow_le_pow_left₀ (le_max_left _ _) ht 2).trans ?_
    exact pair_square _ _
  refine (Finset.sum_le_sum fun s _ ↦ he s).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (square_error k hk A F V) (square_error k hk A (reject k F) V))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end

/-! ## Selecting the test and its records with arbitrary side information -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool

local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "powK" => (2:ℝ)^dimension k

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "RowsAt" h:arg => HelperEntropy.Observation k →
  (Fin (count k) × Fin (width k)) → Option (Limited (dimension k) h)

open SpareEvents (overrun centeredAt)
variable {L : Type} [Fintype L]
local notation "types" => (Fintype.card L : ℝ)

def Witness (d : ℕ) (F : Raw) (u : RowsAt h) :=
  ∀ V : phaseOf, (∑ s, overrun k F u s (V s) ^ 2) ≤ 4 * allowance k d h

theorem witness [Fintype J] (hk : 1 ≤ k) (A : Plan k J d h) (F : Raw)
    (ha : Valid k A F) : Witness k d F (fun X ↦ A.spare (A.read X)) :=
  square_overrun k hk A F ha

theorem selected (a : Ks → L) (F : L → Raw) (u : L → RowsAt h)
    (hu : ∀ l, Witness k d (F l) (u l)) (V : phaseOf) :
    (𝔼 s, overrun k (F (a s)) (u (a s)) s (V s))^2 ≤
      types * (4 * allowance k d h) / powK := by
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b := ∑ s, ∑ l, overrun k (F l) (u l) s (V s) ^ 2)
    (Finset.sum_le_sum fun s _ ↦ Finset.single_le_sum
      (f := fun l ↦ overrun k (F l) (u l) s (V s) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (a s))) ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun l _ ↦ hu l V).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem compare (a : Ks → L) (F : L → Raw) (u : L → RowsAt h)
    (hu : ∀ l, Witness k d (F l) (u l)) (V : phaseOf) :
    (𝔼 s, |centeredAt k s (V s) (F (a s))|) ≤
      penalty k + (𝔼 s, bill k (u (a s)) s) +
        Real.sqrt (types * (4 * allowance k d h) / powK) := by
  refine (Finset.expect_le_expect fun s _ ↦
    SpareEvents.basic k (F (a s)) (u (a s)) s (V s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (Real.le_sqrt_of_sq_le (selected k a F u hu V))

end

end FormalProof4FHE.LWE.GSWOneCircular.ColumnEnergy
