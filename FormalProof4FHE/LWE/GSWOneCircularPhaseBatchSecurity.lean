import FormalProof4FHE.LWE.GSWOneCircularPhaseBatchTranslation

/-! # A sufficient phase identity on an independent ordinary LWE batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseBatch
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open TriangleCenter (yes)
open FreeSet (aux)

open TriangleShuffle (reader masks)
open FirstMask (draw)

open UniversalShuffle (reference)
open IntervalOrdinary (ordinary)

open NativeOrbit (jointly)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

/-! ## Accuracy of the added phase for each fixed secret and helper table -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "cost" => IntervalTriangle.cost k
local notation "J" => FreeSet.index k
local notation "Z" => IntervalOrdinary.correction k
local notation "D" => WideCenter.room k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "errors" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))

def phase (s : Ks) (X : Tr) := X.2 - binaryEmbed s ᵥ* X.1

def Fits (s : Ks) (X : Tr) :=
  ∀ i, B + (LatticeCrypto.centeredRepr ((phase k s X - Z s) i)).natAbs ≤ D

noncomputable def mark (s : Ks) (X : Tr) : ℝ := if Fits k s X then 1 else 0

theorem response (s : Ks) (X : Tr) (A : As) (f : Ys) :
    draw s f A + X = draw s (f + (phase k s X - Z s) + Z s) (A + X.1) := by
  unfold FirstMask.draw phase
  apply Prod.ext
  · rfl
  change (binaryEmbed s ᵥ* A + f) + X.2 = _
  simp only [vecMul_add]
  abel

theorem fits {s : Ks} {X : Tr} (h : Fits k s X) {f : Ys} (hf : f ∈ support errors) :
    ∀ i, (LatticeCrypto.centeredRepr ((f + (phase k s X - Z s)) i)).natAbs ≤ D := by
  intro i
  have he := narrow_support_bound J (f i)
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf i)
  rw [Pi.add_apply]
  exact (centeredRepr_add_natAbs_le _ _).trans ((Nat.add_le_add_right he _).trans (h i))

theorem masks (F : offer) {s : Ks} {X : Tr} (h : Fits k s X) {f : Ys} (hf : f ∈ support errors) :
    (𝔼 A : As, |yes (reader k F (draw s f A + X)) - score honest F|) ≤ WideCenter.cost k := by
  refine le_trans (le_of_eq ?_) (WideCenter.real k F s _ (fits k h hf))
  exact Fintype.expect_equiv (Equiv.addRight X.1) _ _ fun A ↦ by rw [response]; rfl

theorem fresh (F : offer) {s : Ks} {X : Tr} (h : Fits k s X) :
    (expectation (trial s) fun Y ↦ |yes (reader k F (Y + X)) - score honest F|) ≤
      WideCenter.cost k := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← HelperEntropy.exchange]
  exact TriangleShuffle.upper _ _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
    (fun _ hf ↦ masks k F h hf)

end

/-! ## The second moment charges only successful translations -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "cost" => IntervalTriangle.cost k
local notation "unif" => ($ᵗ IntervalTriangle.Table k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s

open UniversalShuffle (second value diff)

theorem charged (F : offer) (s : Ks) (X : Tr) :
    ((TriangleWeak.gap k F)^2 - 2 * WideCenter.cost k) * mark k s X ≤
      expectation (trial s) fun Y ↦ value k F (Y + X) := by
  unfold mark
  split
  next h =>
    rw [mul_one,sub_le_iff_le_add]
    have ht (Y : Tr) : (TriangleWeak.gap k F)^2 ≤ value k F (Y + X) +
        2 * |yes (reader k F (Y + X)) - score honest F| := by
      rw [TriangleWeak.gap,sq_abs]
      exact UniversalShuffle.close (VoteCurve.unit _) (VoteCurve.unit _) (VoteCurve.unit _) le_rfl
    have hh := UniversalShuffle.integrate (trial s) ht
    rw [expectation_const,expectation_add,expectation_const_mul] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (fresh k F h) (by norm_num)))
  rw [mul_zero]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

noncomputable def success (U : Tr → Tr) :=
  𝔼 s : Ks, expectation (trial s) fun X ↦ mark k s (U X)

theorem total (F : offer) (U : Tr → Tr) :
    ((TriangleWeak.gap k F)^2 - 2 * WideCenter.cost k) * success k U ≤ second k (law k U) F := by
  simp only [success,UniversalShuffle.second,law,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← expectation_const_mul]
  exact UniversalShuffle.integrate _ (fun X ↦ charged k F s (U X))

theorem reference (F : offer) : second k unif F ≤ cost := by
  refine le_trans (UniversalShuffle.integrate _ ?_) (TriangleShuffle.reference k F)
  intro X
  have h := VoteCurve.unit (reader k F X)
  have hf : score fair F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have he : |yes (reader k F X) - score fair F| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [h.1,h.2,hf.1,hf.2]
  rw [value,← sq_abs]
  exact pow_le_of_le_one (abs_nonneg _) he (by decide : 2 ≠ (0:ℕ))

theorem compare (F : offer) (U : Tr → Tr) :
    let G := reader k F
    second k (law k U) F ≤ diff k (law k U) unif (jointly G G) +
      2 * diff k (law k U) unif G + cost := by
  have hc : score fair F ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  refine le_trans ?_ (add_le_add le_rfl (reference k F))
  rw [UniversalShuffle.expand,UniversalShuffle.expand]
  let G := reader k F
  have hh := mul_le_mul_of_nonneg_right hc.2 (abs_nonneg
    (score (law k U) G - score unif G))
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (score (law k U) G - score unif G)) hc.1
  unfold UniversalShuffle.diff
  linarith only [hh,hl,le_abs_self (score (law k U) (jointly G G) - score unif (jointly G G))]

end

/-! ## A sufficient approximate phase identity on ordinary samples -/

section
open SeedTransform (Maps Built)
local notation "regular" => OuterLWE.Secure FreeSet.index aux

def Frequent (U : Maps) :=
  ∃ L : Polynomial ℕ, ∀ᶠ i in atTop, 1 ≤ ((L.eval i : ℕ) : ℝ) * success i (U i)

theorem close (hl : regular) {U : Maps} {C : Polynomial ℕ} (hu : Built U C) :
    UniversalShuffle.Close (fun i ↦ law i (U i)) (fun i ↦ $ᵗ IntervalTriangle.Table i) := by
  intro P G hg
  obtain ⟨δ,_,hn,hc⟩ := OuterLWE.uniform_cost _ _ hl (C + queryPoly P)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (finite i C P (hu i) (hg i) (hc i))) hn

theorem second_small (hl : regular) {U : Maps} {C : Polynomial ℕ} (hu : Built U C)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    negligible (fun i ↦ ENNReal.ofReal (UniversalShuffle.second i (law i (U i)) (F i))) := by
  obtain ⟨h₁,h₂⟩ := UniversalShuffle.tested _ _ (close hl hu) P F hf
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (compare i _ _))
    (negligible_ofReal_add (negligible_ofReal_add h₂ (PackedRange.twice h₁))
      IntervalTriangle.small_cost)

theorem estimate (k : ℕ) (U : IntervalTriangle.Table k → IntervalTriangle.Table k)
    (F : ViewObserver k) {z : ℕ} (h : 1 ≤ (z:ℝ) * success k U) :
    (TriangleWeak.gap k F)^2 ≤ 2 * WideCenter.cost k +
      (z:ℝ) * UniversalShuffle.second k (law k U) F := by
  rw [← sub_le_iff_le_add']
  by_cases ht : 0 ≤ (TriangleWeak.gap k F)^2 - 2 * WideCenter.cost k
  · refine le_trans (le_mul_of_one_le_right ht h) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (total k F U) (Nat.cast_nonneg _)
  exact (le_of_not_ge ht).trans (mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))

theorem reduction (hl : regular) {U : Maps} {C : Polynomial ℕ} (hu : Built U C)
    (hs : Frequent U) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    TriangleWeak.Near F := by
  obtain ⟨L,hL⟩ := hs
  refine TableMoment.root (f := fun i ↦ TriangleWeak.gap i (F i)) (fun _ ↦ abs_nonneg _) ?_
    (negligible_ofReal_add (PackedRange.twice WideCenter.small)
      (scaled L (second_small hl hu P F hf)))
  exact hL.mono fun i h ↦ estimate i (U i) (F i) h

theorem family (hl : regular) {U : Maps} {C : Polynomial ℕ} (hu : Built U C)
    (hs : Frequent U) : Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,fun P F hf ↦ ?_⟩
  exact (TriangleWeak.compiled hl P F hf).mpr
    ((TriangleWeak.amplified F).mp (reduction hl hu hs P F hf))

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseBatch
