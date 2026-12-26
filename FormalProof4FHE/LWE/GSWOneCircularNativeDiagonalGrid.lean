import FormalProof4FHE.LWE.GSWOneCircularNativeDiagonalModel

/-! # A diagonal criterion for the original stored-key game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDiagonal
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

/-! ## Stability under the public-response operations -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "Q" => ZMod (modulus k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "R" => wideRadius k

local notation "firstRow" => NativePublic.first k
local notation "j₀" => publicColumn (native k) (n := N) (p := pub) (NativePublic.first k)
local notation "budget" => NativeHints.budget k
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool

local notation "Cube" => Bits (dimension k) → Bits (dimension k) → ℝ
open NativeBias (mean_uniform mean_law)

open NativeHalf (roll halve applyStep after addTop reduce)
open NativePublic (bump lifted permute)
open NativeMeasure (slide check)
local notation "Pair" => Bool → ZMod (modulus k)
local notation "High" => ((modulus k / 2 : ℕ) : ZMod (modulus k))

/-- Rotate the challenged public mask l times. Its response can be any
pair of words. Every other column retains its original stamp. -/
def grid (X : Obs) (l : ℕ) (p : Pair) (s x : Ks) (b : Bool) : Obs :=
  ((roll j₀)^[l] (X + (mark s + adjust k x false)).1,
    Function.update (X + mark s).2 j₀ (p b))

noncomputable def pair (F : Test) (X : Obs) (l : ℕ) (p : Pair) : Cube :=
  fun s x ↦ Pr[= true | F (grid k X l p s x false)].toReal -
    Pr[= true | F (grid k X l p s x true)].toReal

def initial (X : Obs) : Pair := fun b ↦ X.2 j₀ + (↑b.toNat : Q) * High

theorem grid_zero (X : Obs) (s x : Ks) (b : Bool) :
    grid k X 0 (initial k X) s x b = X + (mark s + adjust k x b) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases hj : j = j₀
  · subst j
    simp only [grid,initial,Function.update_self,Prod.snd_add,Pi.add_apply,
      (NativeHalf.public_clean k firstRow s).2,adjust,NativeMeasure.slide,NativeMeasure.check,
      Pi.smul_apply,smul_eq_mul,
      Pi.single_eq_same,Int.cast_natCast,zero_add]
  simp [grid,Function.update_of_ne hj,adjust,NativeMeasure.slide,Pi.single_eq_of_ne hj]

theorem grid_shift (X : Obs) (l : ℕ) (p : Pair) (s x : Ks) (b : Bool) (u : Q) :
    grid k X l p s x b + bump j₀ u = grid k X l (fun i ↦ p i + u) s x b := by
  refine Prod.ext (add_zero _) ?_
  funext j
  by_cases hj : j = j₀
  · subst j; simp [grid,bump]
  simp [grid,bump,Function.update_of_ne hj,Pi.single_eq_of_ne hj]

theorem grid_step (X : Obs) (l : ℕ) (p : Pair) (s x : Ks) (b u v : Bool) :
    halve R j₀ u v (grid k X l p s x b) =
      grid k X (l+1) (fun i ↦ addTop v (reduce R u (p i))) s x b := by
  simp only [halve,grid,Function.iterate_succ_apply',Function.update_self,
    Function.update_idem]

def Quiet (F : Test) := ∀ X l p, energy (pair k F X l p) ≤ budget

theorem fits (d : offer) (h : Quiet k (rawTest d)) : Fits k d := by
  intro X
  have hh := h X 0 (initial k X)
  unfold pair at hh
  simp only [grid_zero,liftObserver] at hh
  exact hh

theorem quiet_after (F : Test) (h : Quiet k F) (z : Q) :
    Quiet k (after F j₀ z) := by
  intro X l p
  unfold pair
  simp only [after,grid_shift]
  exact h X l (fun i ↦ p i + z)

theorem quiet_step (F : Test) (h : Quiet k F) :
    Quiet k (applyStep R j₀ F) := by
  intro X l p
  unfold pair
  simp only [applyStep,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,← Finset.expect_sub_distrib,grid_step]
  apply energy_mean
  intro b
  apply energy_mean
  intro v
  exact h X (l+1) (fun i ↦ addTop v (reduce R b (p i)))

end

/-! ## From diagonal bounds to the stored-key game -/

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D

local notation "budget" => NativeHints.budget k

open NativeBias (mean_uniform mean_law)

open NativeHalf (roll halve applyStep after addTop reduce)
open NativePublic (bump lifted permute)
open NativeMeasure (slide check)
local notation "Ix" => Equiv.Perm (Fin (count k))

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem response_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Quiet i
      (liftObserver (native i) (dimension i) (publicSamples i) (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (NativePublic.advantageAt i (NativePublic.first i) (d i))) := by
  choose G hi hg he using fun i ↦ NativeHalf.stored_preserving i (NativePublic.first i) P (d i)
    (hd i) (fun F ↦ Quiet i (liftObserver (native i) (dimension i) (publicSamples i) (d i)) →
      Quiet i F) (fun F hF h₀ ↦ quiet_step i F (hF h₀))
        (fun F u hF h₀ ↦ quiet_after i F (hF h₀) u) (fun h₀ ↦ h₀)
  have hf : ∀ᶠ i in atTop, Fits i (G i) := by
    filter_upwards [h] with i h₀
    exact fits i _ (hi i h₀)
  have ht := scaled ((Polynomial.X+1)^2)
    (negligible_ofReal_add (high_secure hl (NativeHalf.budget P) G hg hf)
      (negligible_ofReal_add NativeHalf.loss_small NativeHalf.loss_small))
  refine negligible_of_le ?_ ht
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,← two_mul]
  exact he i

def Local (d : offer) :=
  ∀ (π : Ix) (Z : Obs), Quiet k (rawTest (lifted k π Z d))

theorem original_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (h : ∀ᶠ i in atTop, Local i (d i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  choose π Z hz using fun i ↦ NativePublic.finite i (NativePublic.first i) (d i)
  have hs := response_secure hl (queryPoly P) (fun i ↦ lifted i (π i) (Z i) (d i))
    (fun i ↦ NativePublic.gates i P (d i) (hd i) (π i) (Z i))
    (h.mono fun i hi ↦ hi _ _)
  refine negligible_of_le ?_ (negligible_ofReal_add
    (scaled (2*rowPolynomial) hs) (NativeFlip.zero_to_ideal hl P d hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,rowPolynomial_eval,Nat.cast_mul,Nat.cast_ofNat,
    abs_sub_comm (score (zero _ _ _ _) _)]
  exact (abs_sub_le _ _ _).trans (add_le_add (hz i) le_rfl)

def LowRank (d : offer) := ∀ (π : Ix) (Z X : Obs) l p,
  (Matrix.of (pair k (rawTest (lifted k π Z d)) X l p)).rank ≤ budget

theorem lowRank_local (d : offer) (h : LowRank k d) : Local k d := by
  intro π Z X l p
  refine (energy_rank _ ?_).trans (Nat.cast_le.mpr (h π Z X l p))
  intro s x
  have hr (a : ProbComp Bool) : Pr[= true | a].toReal ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  unfold pair
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hr _).1).trans (hr _).2,
    (sub_le_self _ (hr _).1).trans (hr _).2⟩

theorem rank_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (h : ∀ᶠ i in atTop, LowRank i (d i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) :=
  original_secure hl P d hd (h.mono fun i hi ↦ lowRank_local i _ hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDiagonal
