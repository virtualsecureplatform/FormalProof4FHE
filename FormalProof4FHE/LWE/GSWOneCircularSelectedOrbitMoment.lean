import FormalProof4FHE.LWE.GSWOneCircularSplitDigitsSecurity
import FormalProof4FHE.LWE.GSWOneCircularNativeConditionalSecurity

/-! # A second moment indexed by selected binary patterns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SelectedOrbit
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Store" => StoredParity.Circuit.View k
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "sign" u:arg v:arg => (Parity.walsh u v : ℝ)
local notation "uniformView" => GSWOneCircular.ideal (native k) N (publicSamples k)

variable {J : Type} [Fintype J] (p : J → Bits (dimension k))

noncomputable def point (F : J → offer) (s : Ks) (Y : Store) :=
  𝔼 j, sign s (p j) * accept (F j Y)

noncomputable def second (V : Seen) (F : J → offer) :=
  𝔼 s, expectation (V s) fun Y ↦ (point k p F s Y)^2

noncomputable def paired (V : Seen) (F : J → offer) (i j : J) :=
  𝔼 s, sign s (p i) * sign s (p j) * score (V s) (jointly (F i) (F j))

theorem point_square (F : J → offer) (s : Ks) (Y : Store) :
    (point k p F s Y)^2 =
      𝔼 i, 𝔼 j, sign s (p i) * sign s (p j) * accept (jointly (F i) (F j) Y) := by
  rw [point,sq,Finset.expect_mul_expect]
  refine Finset.expect_congr rfl fun i _ ↦ Finset.expect_congr rfl fun j _ ↦ ?_
  rw [agree]
  ring

theorem expand (V : Seen) (F : J → offer) :
    second k p V F = 𝔼 i, 𝔼 j, paired k p V F i j := by
  simp only [second,point_square,NativeSpread.finite_swap,expectation_const_mul,paired,as_expectation]
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun i _ ↦ Finset.expect_comm _ _ _

theorem flat (x y : Ks) :
    (𝔼 s, sign s x * sign s y) = if x = y then (1:ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card,SearchFiber.orthogonal]
  split
  · exact div_self (by positivity)
  exact zero_div _

theorem center (Z : Label) (D : offer) (x y : Ks) :
    (𝔼 s, sign s x * sign s y * score (actual k Z s) D) ≤
      gap k Z D + (if x = y then (1:ℝ) else 0) := by
  let b := score uniformView D
  have hu : b ≤ 1 := by
    unfold b score
    exact (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
  have ht : (𝔼 s, sign s x * sign s y * b) ≤ if x = y then (1:ℝ) else 0 := by
    rw [← Finset.expect_mul,flat]
    split <;> simp [hu]
  refine le_trans ?_ (add_le_add le_rfl ht)
  unfold NativeConditional.gap
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [law_eq,← sub_le_iff_le_add,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  rcases Parity.unit s x with he|he <;> rcases Parity.unit s y with he'|he' <;>
    simp [he,he',NativeConditional.difference,b]

noncomputable def collision := 𝔼 i, 𝔼 j, if p i = p j then (1:ℝ) else 0

theorem finite [Nonempty J] (Z : Label) (F : J → offer) :
    ∃ i j, second k p (actual k Z) F ≤
      gap k Z (jointly (F i) (F j)) + collision k p := by
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun z : J × J ↦ gap k Z (jointly (F z.1) (F z.2))) Finset.univ_nonempty
  refine ⟨i,j,?_⟩
  rw [expand,collision]
  have hs (a : ℝ) (f : J → ℝ) : a + (𝔼 i, f i) = 𝔼 i, (a + f i) := by
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  simp only [hs,paired]
  exact Finset.expect_le_expect fun a _ ↦ Finset.expect_le_expect fun b _ ↦
    (center k Z _ (p a) (p b)).trans (add_le_add (h (a,b) (Finset.mem_univ _)) le_rfl)

theorem injected [Nonempty J] (hi : Function.Injective p) :
    collision k p = 1 / Fintype.card J := by
  unfold collision
  simp only [hi.eq_iff,Fintype.expect_eq_sum_div_card]
  simp [div_eq_mul_inv]

end

end FormalProof4FHE.LWE.GSWOneCircular.SelectedOrbit
