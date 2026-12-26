import FormalProof4FHE.LWE.GSWOneCircularProjectionCellsWeight

/-! # Averaged approximations on compatible secret inputs -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionCells
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open HelperEntropy (padding)
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open NativeBias (uniform_average)
open NativeOrientation (unpacked shiftedMean rawMean maskedGap)
open NativeDisclosure (showBits restored)
open NativeWindow (Clean Shared Wide sample sample_size)
open OrientationBudget (rounds price ratio)
open ProjectionSize (marked reference Transfer Enough)

open LeftoverHash (binarySubsetSum)
open NativeBias (correlated independentMean deviation)
open HelperEntropy (exchange)

/-! ## Averaging all the coins outside the projected comparison -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))

local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)

local notation "scaleOK" => atRoot k ≤ k

local notation "H" => OrientationBudget.rounds d k

open ProjectionSize (payoff low)
open OrientationResidual (dependent separate)

/-- The conditional acceptance averaged over all the other randomness. -/
noncomputable def response (hk : scaleOK) (F : Family) (T : Tmat) (z : im) (s : Ks) :=
  𝔼 b, 𝔼 c, expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
    payoff k d hk (sample k b id F) c x e T z s

theorem dependent_eq (hk : scaleOK) (F : Family) :
    dependent k d hk F = 𝔼 s, correlated (low k d H) (response k d hk F) s := by
  rw [dependent,Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [marked,correlated,response,exchange]
  conv_rhs =>
    arg 2
    ext T
    rw [Finset.expect_comm]
  rw [Finset.expect_comm (Finset.univ : Finset (Tmat)) (Finset.univ : Finset (Ks))]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  rw [Finset.expect_comm]

theorem separate_eq (hk : scaleOK) (F : Family) :
    separate k d hk F = 𝔼 s, independentMean (response k d hk F) s := by
  rw [separate,Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [reference,independentMean,response,payoff,NativeBias.pay,exchange]
  conv_rhs =>
    arg 2
    ext T
    rw [Finset.expect_comm]
  rw [Finset.expect_comm (Finset.univ : Finset (Tmat)) (Finset.univ : Finset (Ks))]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun T _ ↦ ?_
  rw [Finset.expect_comm]

theorem residual_eq (hk : scaleOK) (F : Family) :
    OrientationResidual.residual k d F = |𝔼 z, 𝔼 T,
      cell (low k d H) z (fun U s ↦ response k d hk F U z s) T| := by
  rw [OrientationResidual.residual,dite_eq_left hk,dependent_eq,separate_eq,sum_cells]

end

/-! ## Communication bounds after averaging the simulation -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))

local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))

local notation "Family" => Bits (dimension k) → ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "Half" => (1/2:ℝ)^k

local notation "A" => OrientationBudget.price d k
local notation "H" => OrientationBudget.rounds d k
local notation "room" => 2^16 ≤ ratio d k
local notation "Poly" => Polynomial ℕ

local notation "budget" => (A-2)*N

open ProjectionSize (payoff low)
open OrientationResidual (dependent separate)
local notation "functionAt" => (Tmat) → Ks → ℝ

/-- The sign can depend arbitrarily on T and the reported z. -/
theorem small (hr : room) (z : im) (F : functionAt)
    (h : NativeSparse.Random A budget F) :
    (𝔼 T, |cell (low k d H) z F T|) ≤ Half := by
  apply absolute _ (ProjectionSize.representative k d H)
  exact fun p hp ↦ OrientationResidual.within k d hr (random_mul h p hp)

theorem mass (hr : room) (z : im) :
    (𝔼 T : Tmat, |(𝔼 s, weight (low k d H) z T s) - 1|) ≤ Half := by
  have h := small k d hr z (fun _ _ ↦ 1)
    (NativeWindow.randomized (OrientationResidual.constant_tree _ _ _ _ 1 (by simp)))
  simpa only [cell,mul_one,Finset.expect_const Finset.univ_nonempty] using h

noncomputable def atValue (hk : scaleOK) (F : Family) (z : im) (T : Tmat) (s : Ks) :=
  response k d hk F T z s

/-- Only values at possible secrets must be covered. The total cost is
computed under independent draws, without conditioning on compatibility. -/
def Covered (hk : scaleOK) (F : Family) (ε : ℝ) :=
  ∃ V W : (im) → functionAt,
    (∀ z, NativeSparse.Random A budget (V z)) ∧
    (∀ z, NativeSparse.Random A budget (W z)) ∧
    (∀ z T s, Compatible (low k d H) z T s →
      |atValue k d hk F z T s - V z T s| ≤ W z T s) ∧
    (𝔼 z, 𝔼 T, cost (atValue k d hk F z) (V z) (W z) T) ≤ ε

theorem cell_bound (hr : room) (hk : scaleOK) (F : Family) {ε : ℝ}
    (h : Covered k d hk F ε) :
    (𝔼 z, 𝔼 T, |cell (low k d H) z (atValue k d hk F z) T|) ≤ Half + Half + ε := by
  obtain ⟨V,W,hv,hw,he,hc⟩ := h
  refine le_trans (Finset.expect_le_expect fun z _ ↦ estimate (low k d H) z _ _ _
    (small k d hr z _ (hv z)) (small k d hr z _ (hw z)) (he z)) ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl hc

theorem bound (hr : room) (hk : scaleOK) (F : Family) {ε : ℝ}
    (h : Covered k d hk F ε) :
    OrientationResidual.residual k d F ≤ Half + Half + ε := by
  rw [residual_eq k d hk]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (cell_bound k d hr hk F h))
  exact Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _

theorem security (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Poly) (D : ∀ i, ViewObserver i) (hD : Small D P)
    {ε : ℕ → ℝ} (hε : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (h : ∀ᶠ i in atTop, ∀ hk, Covered i d hk (restored i (D i)) (ε i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply (OrientationResidual.test_iff d hd hl P D hD).mpr
  have he := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add he he) hε)
  filter_upwards [h,smaller,eventually_ge_atTop (2^20)] with i hi hk hh
  exact ENNReal.ofReal_le_ofReal
    (bound i d (OrientationBudget.minimum i d (hd _) (hh.trans (Nat.le_succ i))) hk _ (hi hk))

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionCells
