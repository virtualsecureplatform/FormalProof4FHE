import FormalProof4FHE.LWE.GSWOneCircularLevelPrefixDigits

/-! # Pairwise dispersion and conditional phase averages -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelPrefix
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open FreeSet (aux)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open PhaseBatch (phase)
open UniversalShuffle (diff)
open LevelMoment (moment)

open OnePairPhase (change)

open SquaredBias (expectation_sub)

open LevelUniform (Centered freshGain response uniformGain term)

/-! ## A centered comparison with the mean absolute difference -/

section
variable {A : Type} [Fintype A] [Nonempty A]

noncomputable def orient (a b : ℝ) : ℝ := if a > b then 1 else if a < b then -1 else 0

theorem antisym (a b : ℝ) : orient a b = -orient b a := by
  rcases lt_trichotomy a b with h|h|h
  · simp [orient,h,not_lt.mpr h.le]
  · simp [orient,h]
  simp [orient,h,not_lt.mpr h.le]

noncomputable def rank (f : A → ℝ) (a : A) := 𝔼 b, orient (f a) (f b)

theorem balance (f : A → ℝ) : Centered (rank f) where
  zero := by
    have he : (𝔼 a, rank f a) = -(𝔼 a, rank f a) := by
      unfold rank
      refine Eq.trans (Finset.expect_comm _ _ _) ?_
      simp only [← Finset.expect_neg_distrib]
      exact Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun b _ ↦ antisym _ _
    linarith
  bounded a := by
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
    unfold orient
    split_ifs <;> norm_num

omit [Nonempty A] in
theorem gini (f : A → ℝ) :
    2 * (𝔼 a, rank f a * f a) = 𝔼 x, 𝔼 y, |f y - f x| := by
  have he (x y : ℝ) : |y-x| = orient x y*x + orient y x*y := by
    rcases lt_trichotomy x y with h|h|h
    · simp [orient,h,not_lt.mpr h.le,abs_of_pos (sub_pos.mpr h)]
      ring
    · simp [orient,h]
    simp [orient,h,not_lt.mpr h.le,abs_of_neg (sub_neg.mpr h)]
    ring
  simp only [he,Finset.expect_add_distrib,← Finset.expect_mul]
  rw [Finset.expect_comm (f := fun x y ↦ orient (f y) (f x) * f y)]
  simp only [← Finset.expect_mul,rank,two_mul]

end

/-! ## Conditional means at a fixed prefix of the latent phase -/

section
variable (k z m : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "h₀" => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "Wave" => ZMod (modulus (FreeSet.index k)) → ℝ

def mark (c : Col) (s : Ks) (X : Tr) (a : R) :=
  response k c ((binaryEmbed s ᵥ* X.1) c + a) X

theorem opened (c : Col) (s : Ks) (X : Tr) (a : R) :
    phase k s (mark k c s X a) c = a := by
  simp [PhaseBatch.phase,mark,LevelUniform.response]

noncomputable def diff (c : Col) (V : Map) (s : Ks) (X : Tr) (a b : R) :=
  (LevelUniform.value k V s (mark k c s X a) (response k c b X):ℝ)

noncomputable def mean (c : Col) (V : Map) (a : R) :=
  𝔼 s, expectation (fresh s) fun X ↦ 𝔼 b, diff k c V s X a b

noncomputable def moment (c : Col) (V : Map) :=
  𝔼 a : R, 𝔼 s, expectation (fresh s) fun X ↦ 𝔼 b, (diff k c V s X a b)^2

theorem fixed (c : Col) (V : Map) (u : Wave) (s : Ks) (X : Tr) :
    freshGain k z V c u s X =
      𝔼 a, 𝔼 b, term k z (u a) (diff k c V s X a b) := by
  symm
  refine Fintype.expect_equiv (Equiv.addLeft ((binaryEmbed s ᵥ* X.1) c)) _ _ fun a ↦ ?_
  change _ = 𝔼 b, term k z (u (phase k s (mark k c s X a) c)) (diff k c V s X a b)
  rw [opened]

theorem total (c : Col) (V : Map) (u : Wave) :
    uniformGain k z V c u = h₀/2 * (𝔼 a, u a * mean k c V a) - moment k c V := by
  unfold uniformGain
  have he (s : Ks) :
      expectation (fresh s) (freshGain k z V c u s) =
        𝔼 a, expectation (fresh s) fun X ↦ 𝔼 b, term k z (u a) (diff k c V s X a b) := by
    rw [← Mini.Remix.Roll.Wet.exchange]
    exact congrArg _ (funext (fixed k z c V u s))
  simp only [he]
  rw [Finset.expect_comm]
  simp only [LevelUniform.term,mean,moment,Finset.expect_sub_distrib,← Finset.mul_expect,
    expectation_sub,expectation_const_mul]

variable {H B' : ℕ} (hp : modulus (FreeSet.index k) = H*B')
local notation "Weights" => Fin H → ℝ

noncomputable def profile (c : Col) (V : Map) (j : Fin H) :=
  𝔼 r, mean k c V (words hp (j,r))

theorem partition (c : Col) (V : Map) (u : Weights) :
    uniformGain k z V c (weight hp u) =
      h₀/2 * (𝔼 j, u j * profile k hp c V j) - moment k c V := by
  rw [total,lift hp]
  simp only [weight,high,Equiv.symm_apply_apply,← Finset.mul_expect,profile]

end

end FormalProof4FHE.LWE.GSWOneCircular.LevelPrefix
