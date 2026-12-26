import FormalProof4FHE.LWE.GSWOneCircularWalshProductRate

/-! # Stored observers indexed by the binary secret -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open LeftoverHash (binarySubsetSum)

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment StoredParity.Circuit
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width Small Hard Mixture)
open StoredParity.Circuit.Correction.Worst.Padding (dim_formula)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot smaller)
open GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe observe_blank blank)
open NativeBias (pay payoff uniform_average iid_average Transfer)
open NativeCube (depend lift_bound)
open Extrapolate (score)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Price" => HelperEntropy.charge k
local notation "Half" => (1/2:ℝ)^k
variable {r b h a : ℕ}

def Covered (r : ℕ) (D : Family) := ∀ X, Omits r (pay k D X)

theorem pay_le (D : Family) (X : Obs) (s : K) : |pay k D X s| ≤ 1 := by
  rw [pay,abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact probOutput_le_one)

theorem separation (hk : ScaleOK) (hr : Ready k r b h) (D : Family)
    (hd : Covered k r D) (w : Obs) :
    |(𝔼 s, depend k h hk w D s) - 𝔼 s, NativeBias.benchmark k hk w (D s)| ≤ Half := by
  simp_rw [depend,NativeBias.independent_formula k hk _ w D]
  conv_lhs =>
    arg 1
    lhs
    rw [Finset.expect_comm]
  conv_lhs =>
    arg 1
    rhs
    rw [Finset.expect_comm]
  refine uniform_average _ _ (fun c ↦ ?_)
  simp only [← HelperEntropy.exchange]
  refine iid_average _ _ _ (fun x _ ↦ iid_average _ _ _ (fun e _ ↦ ?_))
  exact compare k hr _ (fun _ _ ↦ pay_le k D _) (fun _ _ ↦ hd _)

theorem lift (hk : ScaleOK) (hr : Ready k r b h) {ε : ℝ} (hx : Transfer k hk a ε)
    (D : Family) (hd : ∀ s, Mixture S (D s) a) (hc : Covered k r D) (t : K) :
    |(𝔼 s, observe k (D s) s t) - 𝔼 s, NativeBias.benchmark k hk (stamp g pub t) (D s)| ≤
      ε + Price + Half := by
  let w := stamp g pub t
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (separation k hk hr D hc w))
  refine uniform_average _ _ (fun s ↦ ?_)
  rw [NativeHints.as_message]
  refine (abs_sub_le _ _ _).trans (add_le_add (hx s w (D s) (hd s)) ?_)
  rw [abs_sub_comm]
  exact lift_bound k h hk hr.offset w D s

noncomputable def meanGap (D : Family) (t : K) :=
  |(𝔼 s, observe k (D s) s t) - 𝔼 s, score uniformView (D s)|

theorem family_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : Bits (dimension i) → ViewObserver i,
        (∀ s, Mixture (StoredParity.Circuit.wires i) (D s) (P.eval i)) →
        Covered i (reserve i) D → ∀ t, meanGap i D t ≤ ε i := by
  obtain ⟨ε,he,hx⟩ := NativeBias.transfer hl P
  obtain ⟨δ,hδ,hu⟩ := NativeSpan.uniform_labels hl P
  have ht := negligible_ofReal_add (negligible_ofReal_add he HelperEntropy.charge_small)
    DiscreteGaussianTail.half_pow_negligible
  have hn := negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible
  refine ⟨_,negligible_ofReal_add ht (negligible_ofReal_add hn hδ),?_⟩
  filter_upwards [hx,hu,smaller,NativeBias.capacity,ready] with i hi ha hk hc hr
  intro D hd hf t
  refine (abs_sub_le _ _ _).trans (add_le_add (lift i hk hr (hi hk) D hd hf t) ?_)
  exact uniform_average _ _ fun s ↦
    NativeBias.fixed_gap i hk hc (hi hk) (D s) (hd s) t (ha _ (hd s) t)

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProduct
