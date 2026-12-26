import FormalProof4FHE.LWE.GSWOneCircularWalshCoverBounds

/-! # Discarding covered frequencies for every polynomial observer -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshCover

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

open WalshBand (band middle cut_square contrast retained scale_cancel)
open WalshTree (Bound radius radius_bound mean_radius Stable)
open Filter

/-! ## The cost of deleting selected frequencies at the native parameters -/

section

open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open WalshBand (term average pointwise)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Half" => (1/2:ℝ)^k
local notation "im" => HelperEntropy.Image k
local notation "Test" => (Fin (dimension k) → im) → im → Bits (dimension k) → ℝ
local notation "readyAt" => Ready k (reserve k) (portion k) (height k)
local notation "low" => NativeCube.lowBits k (height k)
local notation "u" => NativeAux.bits k + k
local notation "room" => 2 * reserve k

def allowance (i : ℕ) := NativeAux.bits i + i
def depth (i : ℕ) := dimension i - 2*reserve i

theorem almost_all (a : ℕ) : ∀ᶠ i in atTop, a * (dimension i - depth i) ≤ dimension i := by
  filter_upwards [vanishing (a*2)] with i hi
  rw [mul_assoc] at hi
  exact (Nat.mul_le_mul_left _ (show dimension i - depth i ≤ 2*reserve i by
    unfold depth
    omega)).trans hi

theorem capacity (hr : readyAt) : N ≤ portion k * (room) ∧
    (allowance k + (u))*2^(height k+1) ≤ room := by
  constructor
  · exact hr.sample.trans (Nat.mul_le_mul_left _ (by omega))
  unfold allowance
  rw [← two_mul,mul_assoc]
  exact Nat.mul_le_mul_left _ hr.count

/-- The selection is arbitrary, including at different projection tables
and different reported sums. Its validity is a combinatorial condition. -/
structure Selection where
  selected : (Test) → (Fin (dimension k) → im) → im → Finset (Bits (dimension k))
  valid : ∀ J T z, Cover (room) (allowance k) (selected J T z)

noncomputable def remainder (Z : Selection k) (J : Test) : Test :=
  fun T z ↦ WalshBand.part (J T z) (band (J T z) \ Z.selected J T z)

noncomputable def residual (hk : ScaleOK) (D : Family) (Z : Selection k) :=
  average k hk D (fun J ↦ contrast low (remainder k Z J))

theorem error (hk : ScaleOK) (hr : readyAt) (D : Family) (Z : Selection k) :
    |term k hk D - residual k hk D Z| ≤ Half := by
  obtain ⟨hn,ha⟩ := capacity k hr
  refine pointwise k hk D _ _ fun c x e ↦ ?_
  exact (discard _ (NativeCube.representative k _) (exponent k) _ _
    hr.moment hr.positive hn ha (fun _ _ ↦ pay_le k D _)
    (Z.valid _)).trans_eq (scale_cancel k)

end

/-! ## The remaining comparison and security when the cover is complete -/

section

open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open WalshBand (term average pointwise)

variable (k : ℕ)
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "offer" => ViewObserver k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Half" => (1/2:ℝ)^k
local notation "readyAt" => Ready k (reserve k) (portion k) (height k)
local notation "room" => 2 * reserve k

noncomputable def contribution (Z : Selection k) (d : offer) : ℝ :=
  if hk : atRoot k ≤ k then |residual k hk (family k d) Z| else 0

theorem close (Z : ∀ i, Selection i) (d : ∀ i, ViewObserver i) :
    negligible (fun i ↦ ENNReal.ofReal
      |WalshBand.contribution i (d i) - contribution i (Z i) (d i)|) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [ready,smaller] with i hr hk
  rw [contribution,WalshBand.contribution,dite_eq_left hk,dite_eq_left hk]
  exact ENNReal.ofReal_le_ofReal ((abs_abs_sub_abs_le_abs_sub _ _).trans (error i hk hr _ (Z i)))

theorem observer_iff (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (Z : ∀ i, Selection i) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) ↔
      negligible (fun i ↦ ENNReal.ofReal (contribution i (Z i) (d i))) :=
  (WalshBand.observer_iff hl P d hd).trans (PairedAverage.equivalent (close Z d))

/-- No restriction on the observer is used to delete the covered frequencies. -/
theorem circular_iff (hl : Hard dimension) (Z : ∀ i, Selection i) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (contribution i (Z i) (d i))) :=
  ⟨fun h P d hd ↦ (observer_iff hl P d hd Z).mp (h P d hd),
    fun h P d hd ↦ (observer_iff hl P d hd Z).mpr (h P d hd)⟩

theorem term_bound (hk : ScaleOK) (hr : readyAt) (D : Family)
    (hd : ∀ X, Cover (room) (allowance k) (band (pay k D X))) :
    |term k hk D| ≤ Half := by
  obtain ⟨hn,ha⟩ := capacity k hr
  have hz : average k hk D (fun _ ↦ 0) = 0 := by
    simp only [WalshBand.average,expectation_const,Finset.expect_const Finset.univ_nonempty]
  conv_lhs => rw [← sub_zero (term _ _ _),← hz]
  refine pointwise k hk D _ _ fun c x e ↦ ?_
  rw [sub_zero]
  refine (extraction _ (NativeCube.representative k _) (exponent k) _
    (fun T z ↦ band (NativeBias.payoff k hk (stamp (native k) (publicSamples k)
      (blank k)) D c x e T z))
    hr.moment hr.positive hn ha (fun _ _ ↦ pay_le k D _) (fun _ _ ↦ hd _)).trans_eq (scale_cancel k)

theorem security (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, ∀ X, Cover (2*reserve i) (allowance i)
      (band (row i (d i) X))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine (WalshBand.observer_iff hl P d hd).mpr
    (negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,ready,smaller] with i hi hr hk
  rw [WalshBand.contribution,dite_eq_left hk]
  refine ENNReal.ofReal_le_ofReal (term_bound i hk hr _ fun X ↦ ?_)
  rw [row_pay,WalshBand.translate]
  exact hi X

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshCover
