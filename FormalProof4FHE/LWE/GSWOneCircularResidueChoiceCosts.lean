import FormalProof4FHE.LWE.GSWOneCircularUpperScoreSecurity

/-! # Bounding both errors for a randomized transformation of all rows -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResidueChoice
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily place)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)

open NativeBias (uniform_average)
open GSWQuadraticPreimageGSW
open RepeatedTests (both joint)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open UpperChoice (Coins draw bottom bias error price fee)
open SparseFlip (fair_rotation)
open UpperScore (Compatible charge)

/-! ## Two costs for an arbitrary transformation of the rounded input -/

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "DType" => ViewObserver k

local notation "Pair" => RoundCarry.Input m k
local notation "uniform" D:arg => score (GSWOneCircular.ideal (native k) (dimension k)
  (publicSamples k)) D

local notation "shift" D:arg Z:arg => RoundCarry.observer m k D ∘ Z

local notation "rand" D:arg => SparseFlip.randomize k D
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "showAt" D:arg Y:arg => accept (RoundCarry.observer m k (SparseFlip.randomize k D) Y)

local notation "trial" Z:arg s:arg r₀:arg => Z (draw m k s r₀)
local notation "amount" D:arg Z:arg s:arg r₀:arg => UpperChoice.error m k (SparseFlip.randomize k D)
  Z s r₀
local notation "goalDiff" D:arg => |MaskLift.target k D|

local notation "YMask" Y:arg => rows.symm ((Y).1.1)
local notation "uniformCost" Z:arg => (𝔼 X, price m k (Z X))
local notation "squareTest" D:arg Z:arg => both (RoundCarry.observer m k D ∘ Z)
  (RoundCarry.observer m k D ∘ Z)

noncomputable def fairCost (Z : Pair → Pair) := uniformCost Z

noncomputable def realCost (Z : Pair → Pair) :=
  𝔼 s, 𝔼 r₀, charge m k (YMask (trial Z s r₀))

theorem finite (hk : ok) (D : DType) (Z : Pair → Pair) :
    (𝔼 s, 𝔼 r₀, UpperChoice.error m k D Z s r₀)^2 ≤
      bias m k (squareTest D Z) + 2*bias m k (shift D Z) + fairCost m k Z := by
  have hv : uniform D ∈ Set.Icc (0:ℝ) 1 := ChosenCorrection.range _
  have hh := ChosenCorrection.absolute (draw m k) (fun _ ↦ shift D Z)
    (fun _ ↦ uniform D) (fun _ ↦ hv)
  rw [UpperChoice.constant,UpperChoice.constant,Finset.expect_const Finset.univ_nonempty] at hh
  refine hh.trans (add_le_add le_rfl (Finset.expect_le_expect fun X _ ↦ ?_))
  exact UpperChoice.point m k hk D (Z X)

def Valid (Y : Pair) := Compatible m k (YMask Y) Y

noncomputable def credit (Y : Pair) : ℝ := if Valid m k Y then 1 else 0

noncomputable def rateGood (Z : Pair → Pair) :=
  𝔼 s, 𝔼 r₀, credit m k (trial Z s r₀)

theorem point (hk : ok) (Y : Pair) (D : DType) :
    credit m k Y * goalDiff D ≤
      (charge m k (YMask Y) + rho) + |showAt D Y - uniform (rand D)| := by
  unfold credit
  split
  · rename_i h
    rw [one_mul,MaskLift.target,fair_rotation]
    exact (abs_sub_le _ _ _).trans (add_le_add
      (by rw [abs_sub_comm]; exact UpperScore.valid m k hk _ _ h D) le_rfl)
  rw [zero_mul]
  exact add_nonneg (UpperScore.nonneg m k hk _ D) (abs_nonneg _)

theorem actual (hk : ok) (Z : Pair → Pair) (D : DType) :
    rateGood m k Z * goalDiff D ≤
      (realCost m k Z + rho) + 𝔼 s, 𝔼 r₀, amount D Z s r₀ := by
  have ht := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Finset.expect_le_expect (s := Finset.univ) fun r₀ _ ↦ point m k hk (trial Z s r₀) D
  simp only [← Finset.expect_mul,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty] at ht
  exact ht

end

/-! ## Average bounds over arbitrary public choices of the circuit -/

section

variable (m : DimFamily) (k : ℕ)
local notation "ok" => atRoot k ≤ k
local notation "loss" => Reduction.loss (count k) (wideRadius k) (retries k)
local notation "DType" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k

local notation "Pair" => RoundCarry.Input m k
local notation "oracle" => RoundCarry.Input m k → ProbComp Bool
local notation "Wire" => RoundCarry.signals m k

local notation "rand" D:arg => SparseFlip.randomize k D
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k

local notation "goalDiff" D:arg => |MaskLift.target k D|

def Accurate (nn : ℕ) (F : ℝ) := ∀ (Y : oracle), Mixture Wire Y nn →
    UpperChoice.bias m k Y ≤ F
local notation "work" D:arg Z:arg => (𝔼 s, 𝔼 r₀, UpperChoice.error m k D Z s r₀)

theorem test_bound (hk : ok) (P Q : Polynomial ℕ) (D : DType) (hd : Mixture S D (P.eval k))
    (Z : Pair → Pair) (hz : Builds Wire (pull Z Wire) (Q.eval k)) {ε δ : ℝ}
    (h₁ : Accurate m k ((Q + NativeTriangle.budget P).eval k) ε)
    (h₂ : Accurate m k (2*((Q + NativeTriangle.budget P).eval k) + 1) δ) :
    (work D Z)^2 ≤ δ + (ε + ε) + fairCost m k Z := by
  have ht := UpperChoice.gates m k hk P Q D hd Z hz
  refine (finite m k hk D Z).trans (add_le_add ?_ le_rfl)
  rw [two_mul]
  rw [two_mul] at h₂
  exact add_le_add (h₂ _ (joint ht ht)) (add_le_add (h₁ _ ht) (h₁ _ ht))

theorem square {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1:ℝ)) f
  simpa only [one_pow,one_mul,Finset.expect_const Finset.univ_nonempty] using h

theorem combined (hk : ok) (P Q : Polynomial ℕ) (D : DType) (hd : Mixture S (rand D) (P.eval k))
    {I : Type} [Fintype I] [Nonempty I] (Z : I → Pair → Pair)
    (hz : ∀ i, Builds Wire (pull (Z i) Wire) (Q.eval k)) {ε δ x y₀ : ℝ}
    (h₁ : Accurate m k ((Q + NativeTriangle.budget P).eval k) ε)
    (h₂ : Accurate m k (2*((Q + NativeTriangle.budget P).eval k) + 1) δ)
    (hx : (𝔼 i, fairCost m k (Z i)) ≤ x) (hy : (𝔼 i, realCost m k (Z i)) ≤ y₀) :
    (𝔼 i, rateGood m k (Z i)) * goalDiff D ≤
      (y₀ + rho) + Real.sqrt (δ + (ε + ε) + x) := by
  have hw := Finset.expect_le_expect (s := Finset.univ) fun i _ ↦
    actual m k hk (Z i) D
  simp only [← Finset.expect_mul,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty] at hw
  refine hw.trans (add_le_add (add_le_add hy le_rfl) (Real.le_sqrt_of_sq_le ?_))
  refine (square (fun i ↦ work (rand D) (Z i))).trans ?_
  have ht := Finset.expect_le_expect (s := Finset.univ) fun i _ ↦
    test_bound m k hk P Q (rand D) hd (Z i) (hz i) h₁ h₂
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at ht
  exact ht.trans (add_le_add le_rfl hx)

end

end FormalProof4FHE.LWE.GSWOneCircular.ResidueChoice
