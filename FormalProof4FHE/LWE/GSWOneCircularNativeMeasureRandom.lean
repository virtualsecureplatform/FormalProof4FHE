import FormalProof4FHE.LWE.GSWOneCircularNativeMeasureParity

/-! # Circular security and a uniform random selector -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativePublic (run)
open NativeParity (offset offset_run)

/-! ## A fair bit and a uniform binary selector -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval queryCost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
open NativeShift (shifted shifted_gates shift_ideal)

local notation "firstRow" => NativePublic.first k
local notation "lawAt" => law k (self k)
local notation "TestBit" => Bool → ViewObserver k
local notation "Tests" => Bits (dimension k) → Bool → ViewObserver k

noncomputable def fairGap (Z : Label) (x : Ks) (D : TestBit) :=
  |(𝔼 s, law k Z s (D (parity x s))) - 𝔼 s, 𝔼 b, law k Z s (D b)|

noncomputable def randomGap (Z : Label) (D : Tests) := 𝔼 x, fairGap k Z x (D x)

theorem fair_eq (Z : Label) (x : Ks) (hx : Active x) (D : TestBit) :
    fairGap k Z x D = link k Z (parity x) D := by
  have hh (s : Ks) :
      (𝔼 b, law k Z s (D b)) = 𝔼 r, law k Z s (D (parity x r)) := by
    rw [parity_fair x hx (fun b ↦ law k Z s (D b)),NativeColumn.fair_coin false]
    rfl
  rw [fairGap,link,Finset.expect_comm (ι := Ks) (κ := Ks)]
  simp only [hh]

theorem fair_le (Z : Label) (x : Ks) (D : TestBit) :
    fairGap k Z x D ≤ 1 := by
  refine uniform_average _ _ (fun s ↦ ?_)
  have h (b : Bool) : law k Z s (D b) ∈ Set.Icc (0:ℝ) 1 :=
    NativeParity.run_range _ _ _ _
  rw [NativeColumn.fair_coin false]
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [(h (parity x s)).1,(h (parity x s)).2,
    (h false).1,(h false).2,(h (!false)).1,(h (!false)).2]

theorem random_bound (Z : Label) (D : Tests) :
    ∃ x, randomGap k Z D ≤ link k Z (parity x) (D x) + (1/2:ℝ)^N := by
  let w := fun x ↦ link k Z (parity x) (D x)
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  refine ⟨x,?_⟩
  let z : Ks := fun _ ↦ false
  have hh (s : Ks) : fairGap k Z s (D s) ≤ w x + if s = z then 1 else 0 := by
    by_cases hs : s = z
    · rw [ite_eq_left hs]
      exact (fair_le k Z s (D s)).trans (le_add_of_nonneg_left (abs_nonneg _))
    have ha : Active s := by
      by_contra! hc
      apply hs
      funext i
      exact Bool.eq_false_iff.mpr (fun h ↦ hc ⟨i,h⟩)
    rw [fair_eq k Z s ha,ite_eq_right hs,add_zero]
    exact hx s (Finset.mem_univ _)
  refine (Finset.expect_le_expect fun s _ ↦ hh s).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    Fintype.expect_eq_sum_div_card]
  simp [w,Bits]

theorem random_eq (D : offer) :
    NativeHalf.gap k firstRow D = 2 * randomGap k (self k) (fun x ↦ applyBit k x D) := by
  have hh (x : Ks) : (𝔼 s, 𝔼 b, lawAt s (applyBit k x D b)) =
      (score realView D + score realView (NativeHalf.flip k firstRow D))/2 := by
    rw [← real_law,← real_law,← Finset.expect_add_distrib,Finset.expect_div]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    rw [NativeColumn.fair_coin (parity x s),apply_law,apply_law]
    simp only [ite_true,Bool.not_eq_self,ite_false]
    rfl
  simp only [randomGap,fairGap,linked,hh,Finset.expect_const Finset.univ_nonempty]
  rw [NativeHalf.gap,show ∀ u v : ℝ, u-(u+v)/2=(u-v)/2 by intros; ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

end

/-! ## Security of a fresh single-bit linear measurement -/

section

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def RandomSecure (Z : Marks) := ∀ (P : Polynomial ℕ)
    (D : ∀ k, Bits (dimension k) → Bool → ViewObserver k),
    (∀ k x b, Mixture (StoredParity.Circuit.wires k) (D k x b) (P.eval k)) →
    negligible (fun k ↦ ENNReal.ofReal (randomGap k (Z k) (D k)))

theorem random_secure {Z : Marks} (hz : Hides Z) : RandomSecure Z := by
  intro P D hd
  choose x hx using fun k ↦ random_bound k (Z k) (D k)
  have h := parity_secure hz x P (fun k ↦ D k (x k)) (fun k ↦ hd k _)
  refine negligible_of_le ?_ (negligible_ofReal_add h DiscreteGaussianTail.half_pow_negligible)
  intro k
  apply ENNReal.ofReal_le_ofReal
  refine (hx k).trans (add_le_add le_rfl ?_)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [dim_formula]
  exact (Nat.le_succ k).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

theorem zero_random (hl : Hard dimension) : RandomSecure 0 := random_secure (zero_hides hl)

/-- The uniform selector is independent of every input to fresh key generation.
The fair and true bit experiments differ only in the bit supplied to the observer. -/
theorem circular_iff_random (hl : Hard dimension) : Circular ↔ RandomSecure self := by
  refine ⟨fun hc ↦ random_secure (self_hides hl hc),fun h ↦ ?_⟩
  apply (NativeHalf.circular_iff_first hl).mpr
  intro P D hd
  have hh := h (queryPoly P) (fun k x ↦ applyBit k x (D k))
    (fun k x ↦ apply_budget k P x _ (hd k))
  refine negligible_of_le ?_ (scaled 2 hh)
  intro k
  rw [random_eq,Polynomial.eval_ofNat,Nat.cast_ofNat]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure
