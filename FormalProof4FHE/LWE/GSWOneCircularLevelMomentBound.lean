import FormalProof4FHE.LWE.GSWOneCircularVariableLevelReader

/-! # Controlling the stored gap at any product level by a second moment -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelMoment
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open FreeSet (aux)
open TriangleCenter (yes)
open FirstMask (draw)
open DigitSlice (Observers)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open VariableLevel (reader)
open NativeOrbit (jointly)
open PhaseBatch (phase law)
open UniversalShuffle (diff)
open SeedTransform (Maps Built)

/-! ## Adding a phase program to an independent ordinary LWE table -/

section
variable (k z : ℕ)
local notation "J" => FreeSet.index k
local notation "r" => (width (FreeSet.index k) / 3)
local notation "b" => (width (FreeSet.index k) - z)
local notation "q" => modulus k
local notation "n" => Nat.choose (aux k) 2
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "D" => 2^(width (FreeSet.index k) - 2*z)
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "lo" => NativeTriangle.low (IntervalTriangle.small_split k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "errors" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "Z" => Triangle.signal («q» := modulus (FreeSet.index k)) (width (FreeSet.index k) - z)

def Accurate (s : Ks) (X : Tr) : Prop :=
  (∀ i, B + (mag ((phase k s X - Z s) i)).natAbs ≤ D) ∧
    ∀ i, lo (phase k s X i) = 0

theorem response (s : Ks) (X : Tr) (A : As) (f : Ys) :
    draw s f A + X = draw s (f + (phase k s X - Z s) + Z s) (A + X.1) := by
  rw [PhaseBatch.response,add_assoc,sub_add_cancel,add_assoc,sub_add_cancel]

theorem fits (hz : z ≤ r) {s : Ks} {X : Tr} (h : Accurate k z s X)
    {f : Ys} (hf : f ∈ support errors) :
    VariableLevel.Fits k z (f + (phase k s X - Z s)) := by
  have he (i : Fin n) := narrow_support_bound J (f i)
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf i)
  constructor
  · intro i
    rw [Pi.add_apply]
    exact (centeredRepr_add_natAbs_le _ _).trans ((Nat.add_le_add_right (he i) _).trans (h.1 i))
  intro i
  rw [Pi.add_apply,Pi.sub_apply,map_add,map_sub,h.2,
    NativeTriangle.low_signal (IntervalTriangle.small_split k) s (pow_dvd_pow 2 (show r ≤ b by omega)),
    sub_zero,add_zero]
  exact (NativeTriangle.low_small (IntervalTriangle.small_split k) _).trans (he i)

theorem masks_bound (hz : z ≤ r) (F : offer) {s : Ks} {X : Tr} (h : Accurate k z s X)
    {f : Ys} (hf : f ∈ support errors) :
    (𝔼 A : As, |yes (reader k z F (draw s f A + X)) - score honest F|) ≤ VariableLevel.cost k z := by
  refine le_trans (le_of_eq ?_) (VariableLevel.honest_average k z hz F s _ (fits k z hz h hf))
  exact Fintype.expect_equiv (Equiv.addRight X.1) _ _ fun A ↦ by rw [response k z]; rfl

theorem shifted (hz : z ≤ r) (F : offer) {s : Ks} {X : Tr} (h : Accurate k z s X) :
    (expectation (trial s) fun Y ↦ |yes (reader k z F (Y + X)) - score honest F|) ≤
      VariableLevel.cost k z := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← HelperEntropy.exchange]
  exact TriangleShuffle.upper _ _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
    (fun _ hf ↦ masks_bound k z hz F h hf)

end

/-! ## A second moment comparison for an arbitrary randomized reader -/

section
variable {X : Type} [Fintype X]

noncomputable def second (P : ProbComp X) (G : X → ProbComp Bool) (c : ℝ) :=
  expectation P fun x ↦ (yes (G x) - c)^2

theorem expand (P : ProbComp X) (G : X → ProbComp Bool) (c : ℝ) :
    second P G c = score P (jointly G G) - 2*c*score P G + c^2 := by
  have he (x : X) : (yes (G x) - c)^2 =
      yes (jointly G G x) - 2*c*yes (G x) + c^2 := by
    have hi : yes (jointly G G x) = yes (G x) * yes (G x) := NativeOrbit.agree _ _ _
    rw [hi]
    ring
  rw [second,funext he]
  simp only [SquaredBias.expectation_sub,expectation_add,expectation_const,
    expectation_const_mul,score,PartialSearch.event]
  rfl

theorem upper (P : ProbComp X) (G : X → ProbComp Bool) {c : ℝ}
    (hc : c ∈ Set.Icc (0:ℝ) 1) :
    second P G c ≤ expectation P fun x ↦ |yes (G x) - c| := by
  apply UniversalShuffle.integrate
  intro x
  have h := VoteCurve.unit (G x)
  have he : |yes (G x) - c| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [h.1,h.2,hc.1,hc.2]
  rw [← sq_abs]
  exact pow_le_of_le_one (abs_nonneg _) he (by decide : 2 ≠ (0:ℕ))

theorem compare (P Q : ProbComp X) (G : X → ProbComp Bool) {c : ℝ}
    (hc : c ∈ Set.Icc (0:ℝ) 1) :
    second P G c ≤ |score P (jointly G G) - score Q (jointly G G)| +
      2 * |score P G - score Q G| + second Q G c := by
  rw [expand,expand]
  have hh := mul_le_mul_of_nonneg_right hc.2 (abs_nonneg (score P G - score Q G))
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (score P G - score Q G)) hc.1
  linarith only [hh,hl,le_abs_self (score P (jointly G G) - score Q (jointly G G))]

end

/-! ## Charging the squared stored advantage on successful translations -/

section
variable (k z : ℕ)
local notation "r" => (width (FreeSet.index k) / 3)
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s

noncomputable def mark (s : Ks) (X : Tr) : ℝ := if Accurate k z s X then 1 else 0

noncomputable def success (U : Tr → Tr) :=
  𝔼 s : Ks, expectation (trial s) fun X ↦ mark k z s (U X)

noncomputable def moment (F : offer) (U : Tr → Tr) :=
  second (law k U) (reader k z F) (score fair F)

theorem charged (hz : z ≤ r) (F : offer) (s : Ks) (X : Tr) :
    ((TriangleWeak.gap k F)^2 - 2 * VariableLevel.cost k z) * mark k z s X ≤
      expectation (trial s) fun Y ↦ (yes (reader k z F (Y+X)) - score fair F)^2 := by
  unfold mark
  split
  next h =>
    rw [mul_one,sub_le_iff_le_add]
    have ht (Y : Tr) : (TriangleWeak.gap k F)^2 ≤
        (yes (reader k z F (Y+X)) - score fair F)^2 +
        2 * |yes (reader k z F (Y+X)) - score honest F| := by
      rw [TriangleWeak.gap,sq_abs]
      exact UniversalShuffle.close (VoteCurve.unit _) (VoteCurve.unit _) (VoteCurve.unit _) le_rfl
    have hh := UniversalShuffle.integrate (trial s) ht
    rw [expectation_const,expectation_add,expectation_const_mul] at hh
    exact hh.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (shifted k z hz F h) (by norm_num)))
  rw [mul_zero]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

theorem total (hz : z ≤ r) (F : offer) (U : Tr → Tr) :
    ((TriangleWeak.gap k F)^2 - 2 * VariableLevel.cost k z) * success k z U ≤
      moment k z F U := by
  simp only [success,moment,second,PhaseBatch.law,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← expectation_const_mul]
  exact UniversalShuffle.integrate _ (fun X ↦ charged k z hz F s (U X))

theorem estimate (hz : z ≤ r) (F : offer) (U : Tr → Tr) {c : ℕ}
    (h : 1 ≤ (c:ℝ) * success k z U) :
    (TriangleWeak.gap k F)^2 ≤ 2 * VariableLevel.cost k z + (c:ℝ) * moment k z F U := by
  rw [← sub_le_iff_le_add']
  by_cases ht : 0 ≤ (TriangleWeak.gap k F)^2 - 2 * VariableLevel.cost k z
  · refine le_trans (le_mul_of_one_le_right ht h) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (total k z hz F U) (Nat.cast_nonneg _)
  exact (le_of_not_ge ht).trans (mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))

end

/-! ## The ordinary LWE assumption bounds the second moment at every schedule -/

section
variable (k z : ℕ)
local notation "offer" => ViewObserver k
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "unif" => ($ᵗ IntervalTriangle.Table k)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem fair_moment (F : offer) :
    second unif (reader k z F) (score fair F) ≤ IntervalTriangle.cost k := by
  refine le_trans (upper _ _ (show score fair F ∈ Set.Icc (0:ℝ) 1 from VoteCurve.unit _)) ?_
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact VariableLevel.ideal k z F

theorem difference (F : offer) (U : Tr → Tr) :
    let G := reader k z F
    moment k z F U ≤ diff k (law k U) unif (jointly G G) +
      2 * diff k (law k U) unif G + IntervalTriangle.cost k :=
  (compare _ _ _ (show score fair F ∈ Set.Icc (0:ℝ) 1 from VoteCurve.unit _)).trans
    (add_le_add le_rfl (fair_moment k z F))

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem small (hl : regular) (z : ℕ → ℕ) {U : Maps} {C : Polynomial ℕ} (hu : Built U C)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    negligible (fun i ↦ ENNReal.ofReal (moment i (z i) (F i) (U i))) := by
  let G := fun i ↦ reader i (z i) (F i)
  have hc := PhaseBatch.close hl hu
  have h₁ := hc (TriangleShuffle.budget P) G
    (fun i ↦ VariableLevel.efficient i (z i) P _ (hf i))
  have h₂ := hc (UniversalShuffle.budget P) (fun i ↦ jointly (G i) (G i))
    (fun i ↦ VariableLevel.jointly_size i (z i) P _ (hf i))
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (difference i (z i) _ _))
    (negligible_ofReal_add (negligible_ofReal_add h₂ (PackedRange.twice h₁))
      IntervalTriangle.small_cost)

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelMoment
