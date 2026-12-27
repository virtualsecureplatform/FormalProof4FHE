import FormalProof4FHE.LWE.GSWOneCircularQuadraticPairGates

/-! # Balancing two conditional GSW evaluations at their shared shift -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticPair
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross shift evaluate scoreAt range freshAt fee
  plus_match minus_match single_match negligible_fee)
open NativeDouble (noise)
open ResponseEnergy (joint joint_rate joint_build)

/-! ## Comparing one and two original fresh evaluations with intermediate LWE -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "thin" => ProbComp.sampleIID (count k) (NativeDouble.noise k)
local notation "offer" => ViewObserver k
local notation "real" => Tangent.Twin.fixed (noise k) (count k)

theorem product {x y z t δ : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (ha : |x-z| ≤ δ) (hb : |y-t| ≤ δ) : |x*y-z*t| ≤ δ+δ := by
  rw [show x*y-z*t = (x-z)*y+z*(y-t) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hy.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy.2).trans ha
  rw [abs_mul,abs_of_nonneg hz.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans hb

theorem at_mask (s : K) (B : Mask) (F : Check) (g : Mask → ℝ) {δ : ℝ}
    (h : ∀ A, ∀ f ∈ support thin,
      |Pr[= true | F (A+B,binaryEmbed s ᵥ* (A+B) + f)].toReal - g A| ≤ δ) :
    |score (real s) F - 𝔼 A, g A| ≤ δ := by
  let J (L : Mask) := expectation thin fun f ↦ Pr[= true | F (L,binaryEmbed s ᵥ* L + f)].toReal
  have he : score (real s) F = 𝔼 A, J (A+B) := by
    simp only [score,Tangent.Twin.fixed,bind_assoc,PartialSearch.event,expectation_pure,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    exact (Fintype.expect_equiv (Equiv.addRight B) _ _ fun _ ↦ rfl).symm
  rw [he]
  refine uniform_average _ _ fun A ↦ ?_
  rw [← expectation_const thin (g A)]
  exact iid_average _ _ _ (h A)

noncomputable def paired (d : offer) (s r : K) (w v : Slot) :=
  𝔼 A, freshAt k d A s (w+cross k s r) * freshAt k d A r (v+cross k s r)

theorem compare (hk : atRoot k ≤ k) (d : offer) (s r : K) (w v : Slot) :
    |score (real s) (pair k d w v (total k s r)) - paired k d s r w v| ≤ fee k + fee k := by
  refine at_mask k s (shift k (total k s r)) _ _ fun A f hf ↦ ?_
  rw [pair_rate]
  dsimp only
  rw [add_sub_cancel_right]
  exact product (QuadraticSpace.range k d A _) (QuadraticSpace.range k d A _)
    (plus_match k hk d A s r w f hf) (minus_match k hk d A s r v f hf)

noncomputable def single (d : offer) (s : K) (w : Slot) :=
  𝔼 A, freshAt k d A s ((w-square k s)+(w-square k s))

theorem compare_single (hk : atRoot k ≤ k) (d : offer) (s : K) (w : Slot) :
    |score (real s) (side k d 0 (w+w) false) - single k d s w| ≤ fee k := by
  refine at_mask k s (shift k 0) _ _ fun A f hf ↦ ?_
  simp only [side,body,Bool.false_eq_true,ite_false,add_sub_cancel_right]
  exact single_match k hk d A s w f hf

end

/-! ## Balancing coupled evaluations with advice chosen from the secret sum -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "offer" => ViewObserver k
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))

abbrev Plan (i : ℕ) := (Fin (dimension i) → ZMod (modulus i)) → ViewObserver i

abbrev Moves (i : ℕ) := (Fin (dimension i) → ZMod (modulus i)) →
  Matrix (Fin (dimension i)) (Fin (dimension i)) (ZMod (modulus i))

def Fits (i : ℕ) (P : Polynomial ℕ) (d : Plan i) :=
  ∀ u, Mixture (StoredParity.Circuit.wires i) (d u) (P.eval i)

noncomputable def price (d : offer) (s r : K) (w v : Slot) :=
  |paired k d s r w v - score unif (pair k d w v (total k s r))|

theorem pair_price (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : Plan i, Fits i P d → ∀ w v : Moves i,
        (𝔼 s, 𝔼 r, let u := total i s r
          price i (d u) s r (w u) (v u)) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := DifferencePrice.family hl (pairBudget P)
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add negligible_fee negligible_fee) he,?_⟩
  filter_upwards [smaller,h] with i hi ht
  intro d hd w v
  let F u := pair i (d u) (w u) (v u) u
  have hu := ht F (fun u ↦ pair_gate i P (d u) (hd u) (w u) (v u) u)
  have hp (s r : Bits (dimension i)) :
      let u := total i s r
      price i (d u) s r (w u) (v u) ≤ fee i + fee i + NativeBlock.loss i (noise i) (F u) s := by
    let u := total i s r
    have ha := compare i hi (d u) s r (w u) (v u)
    rw [abs_sub_comm] at ha
    exact (abs_sub_le _ _ _).trans (add_le_add ha le_rfl)
  refine (Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun r _ ↦ hp s r).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl hu

/-- The same advice can select the circuit and all three shifts. -/
theorem balanced (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : Plan i, Fits i P d → ∀ w v t : Moves i,
        (𝔼 s, 𝔼 r, let u := total i s r
          |paired i (d u) s r (w u) (v u) -
            paired i (d u) s r (w u + t u) (v u - t u)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := pair_price hl P
  refine ⟨_,negligible_ofReal_add he he,?_⟩
  filter_upwards [h] with i hi
  intro d hd w v t
  refine le_trans ?_ (add_le_add (hi d hd w v)
    (hi d hd (fun u ↦ w u + t u) (fun u ↦ v u - t u)))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun r _ ↦ ?_
  dsimp only [price]
  rw [same i _ _ _ (t (total i s r)),abs_sub_comm (paired i _ _ _ (_ + _) _)]
  exact abs_sub_le _ _ _

/-- On an even shift coset the quadratic signal can be absorbed into the shift. -/
theorem single_price (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ d : ViewObserver i, Mixture (StoredParity.Circuit.wires i) d (P.eval i) →
        ∀ w, (𝔼 s, |single i d s w - score (GSWOneCircular.ideal (native i) (dimension i)
          (publicSamples i)) d|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := DifferencePrice.family hl (budget P)
  refine ⟨_,negligible_ofReal_add negligible_fee he,?_⟩
  filter_upwards [smaller,h] with i hi ht
  intro d hd w
  let F := side i d 0 (w+w) false
  have hu := ht (fun _ ↦ F) (fun _ ↦ compiled i P d hd 0 (w+w) false)
  simp only [Finset.expect_const Finset.univ_nonempty,NativeBlock.loss,F,uniform] at hu
  refine le_trans ?_ (add_le_add le_rfl hu)
  conv_rhs => lhs; rw [← Finset.expect_const (ι := Bits (dimension i)) Finset.univ_nonempty (fee i)]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have ha := compare_single i hi d s w
  rw [abs_sub_comm] at ha
  exact (abs_sub_le _ _ _).trans (add_le_add ha le_rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticPair
