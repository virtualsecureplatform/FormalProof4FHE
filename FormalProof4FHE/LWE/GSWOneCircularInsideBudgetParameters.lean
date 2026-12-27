import FormalProof4FHE.LWE.GSWOneCircularInsideRowsSecurity
import FormalProof4FHE.LWE.GSWOneCircularFreshSphereCount

/-! # A sufficient number of secret positions for the internal comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.InsideBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open SpareColumns (Limited)
open Mini.Remix (atRoot)
open ColumnEnergy (allowance)
open TFHE.NoiseBounds
open InsideRows (Fits)
open FreshEntropy (reserve)
open PrecisionGates (twoWidths twoWidths_fits)
open IntervalBits (band)

/-! ## Parameters for complete columns after the overlap counts -/

section

variable (k : ℕ)
local notation "N" => dimension k

local notation "Card" => count k

local notation "W" => width k

variable {h : ℕ}

variable {d : ℕ} {J : Type}
local notation "iflags" h:arg => Fintype.card ((Fin (count k) × Fin (width k)) ×
  Option (Limited (dimension k) h))

local notation "amount" h:arg => ((iflags h : ℝ) + 1)
local notation "choices" d:arg => (Fintype.card (Limited (count k) d) : ℝ)
local notation "digits" => ((count k * width k : ℕ) : ℝ)

variable {L : Type} [Fintype L]

local notation "loan" r:arg => ((dimension k : ℝ) + 1)^r

local notation "R" => Nat.clog 2 (dimension k + 1)

/-- The residual secret length covers the overlap counts, the row choices
and the complete columns, with a margin for the failure probabilities. -/
def length (r d : ℕ) :=
  let h := reserve k r
  (R + 1) * h + (k + scale k) * d + 2*k + 5

theorem reserve_le (r d : ℕ) : reserve k r ≤ length k r d := by
  unfold length
  dsimp only
  rw [add_mul,one_mul]
  omega

def Sizes := Card + 1 ≤ 2^k ∧ Card * W * 2 + 1 ≤ 2^k

theorem eventually_sizes : ∀ᶠ i in atTop, Sizes i := by
  filter_upwards [eventually_polynomial_lt (rowPolynomial+1),
    eventually_polynomial_lt (rowPolynomial * (Polynomial.X+1)^2 * 2+1)] with i hc hm
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,rowPolynomial_eval] at hc hm
  exact ⟨hc.le,hm.le⟩

theorem sizes (hs : Sizes k) : 1 + digits ≤ (2:ℝ)^k := by
  have ht : 1 + Card * W ≤ 2^k := by have := hs.2; omega
  exact_mod_cast ht

theorem info (r : ℕ) : loan r ≤ (2:ℝ)^(R*r) := by
  have hn : N + 1 ≤ 2^R := Nat.le_pow_clog (by decide : 1 < 2) _
  rw [pow_mul]
  exact_mod_cast Nat.pow_le_pow_left hn r

theorem first (hs : Sizes k) (r : ℕ) :
    digits * (loan r * (1/2:ℝ)^reserve k r) ≤ (1/2:ℝ)^k := by
  have hm : digits ≤ (2:ℝ)^k := (le_add_of_nonneg_left (by norm_num)).trans (sizes k hs)
  refine (mul_le_mul hm (mul_le_mul_of_nonneg_right (info k r) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [reserve,div_pow,div_pow,one_pow,one_pow,← mul_assoc,← pow_add,mul_one_div,
    div_eq_div_iff (by positivity) (by positivity),← pow_add,one_mul]
  congr 1
  omega

theorem column (hs : Sizes k) (d : ℕ) : choices d ≤ (2:ℝ)^(k*d) := by
  have ht := (SpareColumns.choices Card d).trans (Nat.pow_le_pow_left hs.1 d)
  rw [pow_mul]
  exact_mod_cast ht

theorem reports (hs : Sizes k) (h : ℕ) : amount h ≤ (2:ℝ)^(k+R*h) := by
  have hn : N+1 ≤ 2^R := Nat.le_pow_clog (by decide : 1 < 2) _
  have ht := (SpareColumns.count_flags k h).trans (Nat.mul_le_mul hs.2 (Nat.pow_le_pow_left hn h))
  rw [pow_add,pow_mul]
  exact_mod_cast ht

end

/-! ## The two statistical margins -/

section

variable (k : ℕ)

local notation "Rows" => Finset (Fin (dimension k))

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "cost" d:arg => 8 * ((2:ℝ)^scale k)^d

variable {L : Type} [Fintype L]

local notation "loan" r:arg => ((dimension k : ℝ) + 1)^r

local notation "aux" => twoWidths (atRoot k)

theorem second (hs : Sizes k) (r d : ℕ) :
    loan r * (4 * allowance k d (reserve k r)) * (2:ℝ)^(2*k) ≤ (2:ℝ)^length k r d := by
  let h := reserve k r
  have hh := reports k hs h
  have he := mul_le_mul (column k hs d)
    (mul_le_mul hh (mul_le_mul_of_nonneg_left (sizes k hs)
      (by positivity : 0 ≤ cost d)) (by positivity) (by positivity))
    (by positivity) (by positivity)
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul (info k r)
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) (by positivity)
    (by positivity)) (by positivity : 0 ≤ (2:ℝ)^(2*k))
  refine hv.trans_eq ?_
  rw [← pow_mul,show (4:ℝ) = 2^2 by norm_num,show (8:ℝ) = 2^3 by norm_num]
  simp only [← pow_add]
  congr 1
  simp only [length,h,reserve]
  ring

theorem fits (hs : Sizes k) {t : ℕ} (r d : ℕ) (ht : length k r d ≤ t) :
    Fits k t d (reserve k r) r :=
  ⟨first k hs r,(second k hs r d).trans (pow_le_pow_right₀ (by norm_num) ht)⟩

def rows (i : ℕ) := reserve i (twoWidths (atRoot i))
def threshold (i : ℕ) := length i (twoWidths (atRoot i)) (band i)

theorem legal (hs : Sizes k) {T : Rows} (ht : threshold k ≤ T.card) :
    reserve k aux ≤ T.card ∧ Fits k T.card (band k) (rows k) aux :=
  ⟨(reserve_le k _ _).trans ht,fits k hs _ _ ht⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.InsideBudget
