import FormalProof4FHE.LWE.GSWOneCircularWalshMatchComparison

/-! # Character-dependent frequency selection on the original fresh key -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshMatch

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open WalshBand (band part cut_signal middle contrast retained)

/-! ## Averaging the matched terms over all auxiliary coins -/

section

open OracleComp BoundedMoment Filter
open scoped FormalProof4FHE ENNReal
open WalshBand (term scale_cancel pointwise contribution)
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay payoff)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)

section

variable (k : ℕ)
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Half" => (1/2:ℝ)^k
local notation "low" => NativeCube.lowBits k (height k)
local notation "origin" => stamp g pub (blank k)
local notation "degree" => NativeAux.bits k + k

noncomputable def portionSum (hk : ScaleOK) (D : Family) :=
  WalshBand.average k hk D (partialMean (degree) low)

theorem portion_error (hk : ScaleOK) (D : Family) :
    |term k hk D - portionSum k hk D| ≤ Half + Half := by
  refine pointwise k hk D _ _ fun c x e ↦ ?_
  refine (comparison _ _ (fun _ _ ↦ pay_le k D _)).trans_eq ?_
  rw [mul_add,scale_cancel]

noncomputable def value (d : offer) : ℝ :=
  if hk : atRoot k ≤ k then |portionSum k hk (family k d)| else 0

theorem close (d : offer) :
    |contribution k d - value k d| ≤ Half + Half := by
  unfold contribution value
  split
  next hk => exact (abs_abs_sub_abs_le_abs_sub _ _).trans (portion_error k hk _)
  simp only [sub_self,abs_zero]
  positivity

def Sparse (d : offer) :=
  ∀ (hk : ScaleOK) c x e, Rare (degree) (height k) (payoff k hk origin (family k d) c x e)

theorem sparse_bound (d : offer) (hs : Sparse k d) : value k d ≤ Half := by
  unfold value
  split
  next hk =>
    let D := family k d
    have hz : WalshBand.average k hk D (fun _ ↦ 0) = 0 := by
      simp only [WalshBand.average,expectation_const,Finset.expect_const Finset.univ_nonempty]
    conv_lhs => rw [← sub_zero (portionSum _ _ _),← hz]
    refine pointwise k hk D _ _ fun c x e ↦ ?_
    rw [sub_zero]
    exact (rare_bound _ (NativeCube.representative k _) (exponent k) _
      (fun _ _ ↦ pay_le k D _) (hs hk c x e)).trans_eq (scale_cancel k)
  positivity

end

end

/-! ## The exact remaining signed comparison for the original observer -/

section

open OracleComp BoundedMoment Filter
open scoped FormalProof4FHE ENNReal
open WalshBand (term scale_cancel pointwise contribution)
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small Hard)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open NativeBias (pay payoff)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)

section

variable (k : ℕ)

theorem distance (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal
      |advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i) -
        value i (d i)|) := by
  have hh := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (WalshBand.close hl P d hd)
    (negligible_ofReal_add hh hh))
  exact Eventually.of_forall fun i ↦ ENNReal.ofReal_le_ofReal
    ((abs_sub_le _ (contribution i (d i)) _).trans (add_le_add le_rfl (close i (d i))))

theorem observer_iff (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) ↔
      negligible (fun i ↦ ENNReal.ofReal (value i (d i))) :=
  PairedAverage.equivalent (distance hl P d hd)

/-- The two magnitudes now have to match at each retained frequency.
Their signed sum, averaged before taking absolute value, is still unresolved. -/
theorem circular_iff (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (value i (d i))) :=
  ⟨fun h P d hd ↦ (observer_iff hl P d hd).mp (h P d hd),
    fun h P d hd ↦ (observer_iff hl P d hd).mpr (h P d hd)⟩

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, Sparse i (d i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  refine (observer_iff hl P d hd).mpr
    (negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h] with i hi
  exact ENNReal.ofReal_le_ofReal (sparse_bound i _ hi)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshMatch
