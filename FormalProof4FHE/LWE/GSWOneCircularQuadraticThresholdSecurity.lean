import FormalProof4FHE.LWE.GSWOneCircularQuadraticThresholdTest

/-! # Security for the high bit of a mask-selected measurement -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticThreshold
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
open QuadraticSpace (embed square cross freshAt average)
open ResponseEnergy (rate)
open CyclicIntervals (highBit bit curve endpoints)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open QuadraticMeasurements (Smooth)

/-! ## Transferring the endpoint bounds to the real and uniform stored views -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "freshView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "Item" => StoredParity.Circuit.View k
local notation "Tester" => StoredParity.Circuit.View k → Bool

def test (d : Tester) (X : Item) : ProbComp Bool := pure (d X)

theorem mixture (d : Tester) {r : ℕ} (hd : Builds S {d} r) : Mixture S (test k d) r :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ d,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ hd,fun _ ↦ by simp [test]⟩

theorem monotone {F G : offer} (h : ∀ A y, rate k F A y ≤ rate k G A y) :
    score freshView F ≤ score freshView G ∧ score idealView F ≤ score idealView G := by
  simp only [ResponseEnergy.source,ResponseEnergy.average,ResponseEnergy.point,ResponseEnergy.ideal,
    ResponseEnergy.baseline]
  constructor
  · refine Finset.expect_le_expect fun A _ ↦ Finset.expect_le_expect fun s _ ↦ ?_
    unfold expectation
    exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (h _ _) ENNReal.toReal_nonneg
  exact Finset.expect_le_expect fun A _ ↦ Finset.expect_le_expect fun y _ ↦ h A y

variable {d : StoredParity.Circuit.View k → Bool}

theorem sandwich (h : Form k d) (m : ℕ) (hm : m ≤ modulus k/2) (A : Mask) (y : Body) :
    rate k (observer k h false m) A y ≤ rate k (test k d) A y ∧
    rate k (test k d) A y ≤ rate k (observer k h true m) A y := by
  have he : rate k (test k d) A y = CyclicIntervals.bit (h.label A y (highBit (h.phase A y))) := by
    rw [ResponseEnergy.rate,test,h.reads]
    cases h.label A y (highBit (h.phase A y)) <;> simp [CyclicIntervals.bit]
  rw [he,rate_eq,rate_eq]
  exact CyclicIntervals.sandwich (even k) hm _ _

theorem upper (h : Form k d) (m : ℕ) (hm : m ≤ modulus k/2) :
    ResponseEnergy.origin k (test k d) ≤ 2*(m:ℝ)/modulus k +
      (ResponseEnergy.origin k (observer k h false m) + ResponseEnergy.origin k (observer k h true m)) := by
  have hl := monotone k (fun A y ↦ (sandwich k h m hm A y).1)
  have hu := monotone k (fun A y ↦ (sandwich k h m hm A y).2)
  have hg := gap k h m hm
  simp only [ResponseEnergy.origin_eq]
  have h1 := le_abs_self (score freshView (observer k h true m) - score idealView (observer k h true m))
  have h2 := neg_le_abs (score freshView (observer k h false m) - score idealView (observer k h false m))
  have h3 := abs_nonneg (score freshView (observer k h true m) - score idealView (observer k h true m))
  have h4 := abs_nonneg (score freshView (observer k h false m) - score idealView (observer k h false m))
  exact abs_le.mpr ⟨by linarith only [hl.1,hu.2,hg,h2,h3],
    by linarith only [hu.1,hl.2,hg,h1,h4]⟩

end

/-! ## A hard threshold of a mask-selected linear measurement -/

section

open scoped Topology

noncomputable def scalePoly (a : ℕ) : Polynomial ℕ := 2*(Polynomial.X+1)^(a+1)

def window (a i : ℕ) := modulus i / (2*(i+1)^(a+1))

theorem fits (a i : ℕ) : window a i ≤ modulus i/2 ∧
    modulus i ≤ (window a i + 1)*(scalePoly a).eval i := by
  have he : (scalePoly a).eval i = 2*(i+1)^(a+1) := by simp [scalePoly]
  rw [he,window]
  refine ⟨Nat.div_le_div_left (Nat.le_mul_of_pos_right _ (by positivity)) (by decide),?_⟩
  exact ((Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)).le

theorem loss (a i : ℕ) : 2*(window a i:ℝ)/modulus i ≤ QuadraticKernel.error a i := by
  have h : 2 * window a i * (i+1)^(a+1) ≤ modulus i := by
    rw [mul_comm 2,mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hq : (0:ℝ) < modulus i := by exact_mod_cast NeZero.pos (modulus i)
  rw [QuadraticKernel.error,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

variable (d : ∀ i, StoredParity.Circuit.View i → Bool) (h : ∀ i, Form i (d i))

def endpoint (up : Bool) (a i : ℕ) := observer i (h i) up (window a i)

theorem endpoint_small (hl : Hard dimension) (P : Polynomial ℕ)
    (hd : ∀ i, Builds (StoredParity.Circuit.wires i) {d i} (P.eval i)) (up : Bool) (a : ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (ResponseEnergy.origin i (endpoint d h up a i))) := by
  have hc : Small (endpoint d h up a) (budget P) :=
    fun i ↦ compiled i (h i) up _ P (hd i)
  apply (ResponseEnergy.original_iff hl _ _ hc).mp
  exact QuadraticMeasurements.original hl _ _ hc 1 (scalePoly a)
    (Eventually.of_forall fun i ↦ smooth i (h i) up _ _ (fits a i).2)

include h in
theorem original (hl : Hard dimension) (P : Polynomial ℕ)
    (hd : ∀ i, Builds (StoredParity.Circuit.wires i) {d i} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (test i (d i)))) := by
  have ht : Small (fun i ↦ test i (d i)) P := fun i ↦ mixture i (d i) (hd i)
  apply (ResponseEnergy.original_iff hl _ _ ht).mpr
  rw [negligible_ofReal_iff (fun i ↦
    show 0 ≤ ResponseEnergy.origin i (test i (d i)) from abs_nonneg _)]
  intro a
  have hz := negligible_ofReal_add (endpoint_small d h hl P hd false a)
    (endpoint_small d h hl P hd true a)
  have hs := (negligible_ofReal_iff (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))).mp hz a
  have hu := (QuadraticKernel.error_limit a).add hs
  rw [zero_add] at hu
  refine squeeze_zero (fun i ↦ mul_nonneg (by positivity) (abs_nonneg _)) ?_ hu
  intro i
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((upper i (h i) _ (fits a i).1).trans (add_le_add (loss a i) le_rfl)) (by positivity)

end

/-! ## The high bit of one sum with a fixed unit coefficient -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Tester" => StoredParity.Circuit.View k → Bool

def linear (d : Tester) (j : Fin M) (f : Mask → Fin (count k) → R) (a : Mask → R)
    (hj : ∀ A, f A j = 1)
    (he : ∀ A y, d (save (A,y)) = highBit ((f A ⬝ᵥ y) + a A)) : Form k d where
  move t := Pi.single j t
  meter A := {
    toFun := fun y ↦ f A ⬝ᵥ y
    map_zero' := dotProduct_zero _
    map_add' := fun _ _ ↦ dotProduct_add _ _ _
  }
  phase A y := (f A ⬝ᵥ y) + a A
  label _ _ := id
  reads A y := he A y
  advance A y t := by rw [dotProduct_add,dotProduct_single,hj,one_mul,add_right_comm]
  stable _ _ _ := rfl
  linked A y w := by rw [dotProduct_add,add_right_comm]; rfl
  invariant _ _ _ := rfl

end

/-- All other coefficients and the offset may depend arbitrarily on the full mask. -/
theorem linear_bit (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, StoredParity.Circuit.View i → Bool)
    (hd : ∀ i, Builds (StoredParity.Circuit.wires i) {d i} (P.eval i))
    (j : ∀ i, Fin (count i))
    (f : ∀ i, PlantedMasks.Mask i → Fin (count i) → ZMod (modulus i))
    (a : ∀ i, PlantedMasks.Mask i → ZMod (modulus i))
    (hj : ∀ i A, f i A (j i) = 1)
    (he : ∀ i A y, d i (storeTranscript (native i) (n := dimension i) (p := publicSamples i) (A,y)) =
      highBit ((f i A ⬝ᵥ y) + a i A)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (test i (d i)))) :=
  original d (fun i ↦ linear i (d i) (j i) (f i) (a i) (hj i) (he i)) hl P hd

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticThreshold
