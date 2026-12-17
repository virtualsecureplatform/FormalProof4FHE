import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVoteMargin

/-! # An average hinge loss only on accepted-to-rejected pairs -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
namespace Blur


noncomputable def deficit (p : Panel k n) (f : (Tr) → Bool) (z : Delta)
    (s : Secret k) (X : Tr) :=
  if candidateTest k f s X = true ∧ candidateTest k f s (bodyAdd k z X) = false then
    max 0 (1 - (votes k p s X - votes k p s (bodyAdd k z X)))
  else 0

theorem deficit_zero (p : Panel k n) (f : (Tr) → Bool) (z : Delta) (h : RanksBodies k p f) :
    trial k 0 (deficit k p f z) = 0 := by
  have hz (s : Secret k) (X : Tr) : deficit k p f z s X = 0 := by
    unfold deficit
    split
    · rename_i ha
      exact max_eq_left (sub_nonpos.mpr (h _ _ _ rfl (fun _ ↦ rfl) ha.1 ha.2))
    rfl
  simp only [trial,hz,Finset.expect_const Finset.univ_nonempty]

theorem loss_margin (p : Panel k n) (f : (Tr) → Bool) (z : Delta) :
    1 ≤ trial k 0 (deficit k p f z) + (trial k 0 (votes k p) - trial k z (votes k p)) +
      (1+weight k p) * (1-trial k 0 (target k f) + trial k z (target k f)) := by
  have e {α : Type} [Fintype α] [Nonempty α] (L F G H I : α → ℝ) (w : ℝ)
      (he : ∀ a, 1 ≤ L a + (F a - G a) + w * (1-H a + I a)) :
      1 ≤ (𝔼 a, L a) + ((𝔼 a, F a) - (𝔼 a, G a)) + w * (1-(𝔼 a, H a) + (𝔼 a, I a)) := by
    have hh := Finset.expect_le_expect (s := Finset.univ) (fun a _ ↦ he a)
    simpa only [Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.mul_expect,
      Finset.expect_const Finset.univ_nonempty] using hh
  have pt (s : Secret k) (X : Tr) :
      1 ≤ deficit k p f z s X + (votes k p s X - votes k p s (bodyAdd k z X)) +
        (1+weight k p) * (1-target k f s X + target k f s (bodyAdd k z X)) := by
    have hx := (votes_range k p s X).1
    have hy := (votes_range k p s (bodyAdd k z X)).2
    have hw : 0 ≤ weight k p := Finset.sum_nonneg (fun j _ ↦ p.pos j)
    cases hX : candidateTest k f s X <;> cases hY : candidateTest k f s (bodyAdd k z X)
    · simp [deficit,target,flag,hX,hY]; linarith only [hx,hy]
    · simp [deficit,target,flag,hX,hY]; linarith only [hx,hy,hw]
    · simp [deficit,target,flag,hX,hY]
      exact sub_le_iff_le_add.mp (le_max_right _ _)
    · simp [deficit,target,flag,hX,hY]; linarith only [hx,hy]
  have h0 (X : Tr) : bodyAdd k 0 X = X := by simp [bodyAdd]
  simp only [trial,respond_body,h0]
  apply e
  intro A
  apply e
  intro s
  apply e
  intro x
  exact pt _ _

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
