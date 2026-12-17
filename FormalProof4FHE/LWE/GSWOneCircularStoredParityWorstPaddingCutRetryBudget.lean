import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRetrySuccess

/-! # Error budgets at the smaller index -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

noncomputable def quota (l : ℕ) : ℝ := 1/(8*(dimension l:ℝ)^2)

theorem price_small : negligible (fun i ↦ ENNReal.ofReal (mixPrice (atRoot i))) := by
  apply index_negligible (f := fun i ↦ ENNReal.ofReal (mixPrice i))
  simpa only [mixPrice,rowPolynomial_eval] using
    scaled rowPolynomial DiscreteGaussianTail.half_pow_negligible

theorem within {g : ℕ → ℝ} (hg : negligible (fun i ↦ ENNReal.ofReal (g i)))
    (hn : ∀ i, 0 ≤ g i) :
    ∀ᶠ i in atTop, g i ≤ quota (atRoot i) := by
  filter_upwards [smaller,eventually_small (scaled (8*size^2) hg)] with i hi he
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,size_eq] at he
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at he
  have hm := poly_mono size hi
  rw [size_eq,size_eq] at hm
  have hd : 0 < dimension (atRoot i) := by rw [dim_formula]; positivity
  rw [quota,le_div_iff₀ (by positivity),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (by gcongr) (hn i)) he.le

theorem fees (A : Polynomial ℕ) : ∀ᶠ i in atTop,
    ((A.eval i : ℕ):ℝ)*mixPrice (atRoot i) ≤ quota (atRoot i) :=
  within (scaled A price_small) (by intro i; unfold mixPrice; positivity)

theorem tail : ∀ᶠ i in atTop, (1/2:ℝ)^i ≤ quota (atRoot i) :=
  within DiscreteGaussianTail.half_pow_negligible (by intro i; positivity)

theorem total_loss :
    (Fintype.card {j : Edge k // live k (atRoot k) j}:ℝ) * (3*quota (atRoot k)) ≤ 1/2 := by
  have hc : (Fintype.card {j : Edge k // live k (atRoot k) j}:ℝ) ≤
      (dimension (atRoot k):ℝ)^2 := by exact_mod_cast active_count k
  have hd : 0 < dimension (atRoot k) := by rw [dim_formula]; positivity
  unfold quota
  refine (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 3*(1/(8*(dimension (atRoot k):ℝ)^2)))).trans ?_
  field_simp
  norm_num

end Mini.Remix.Roll

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
