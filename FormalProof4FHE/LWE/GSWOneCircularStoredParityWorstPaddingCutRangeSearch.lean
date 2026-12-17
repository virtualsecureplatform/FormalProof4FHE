import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRangeWitness

/-! # Finding any shift consistent with the supplied exterior answer -/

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
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur



structure Finder (budget : ℕ) where
  U : Finset (Fin N)
  card : U.card = hiddenSize k
  p : Secret k → (Tr) → Prediction.Bits U.card
  built : ∀ t j, Builds (Src) {fun X ↦ p t X j} budget

noncomputable def findRate (g : (Tr) → Secret k) (f : Finder k n) :=
  plug k g f.U (verifyShift k g f.U f.p)

theorem verified_density (g : (Tr) → Secret k) (f : Finder k n) :
    outerDensity k f.U (verifyShift k g f.U f.p) ≤ outerDensity k f.U (attainable k g f.U) := by
  unfold outerDensity density
  apply Finset.expect_le_expect
  intro s _
  apply Finset.expect_le_expect
  intro X _
  simp only [verifyShift,attainable,decide_eq_true_eq]
  unfold flag
  split
  · rename_i he
    have hx : ∃ z, cubeOutput k g (canonical k f.U) X z = maskOff k f.U s := ⟨_,he⟩
    rw [ite_eq_left hx]
  split <;> norm_num

theorem find_bound (hl : Hard dimension) (J K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun Y ↦ g Y o} (J.eval i)) →
        ∀ f : Finder i (K.eval i),
          findRate i g f ≤ coarseLoss i (coarseUnit i) g (rootRadius i) + ε i := by
  obtain ⟨ε,hε,h⟩ := plug_upper hl (checkCost J K)
  refine ⟨_,negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible hε,?_⟩
  filter_upwards [h,hidden_sparse 4,eventually_ge_atTop 1] with i hi hs hk
  intro g hg f
  have ht : 2*(i+1) ≤ dimension i := by
    rw [dim_formula]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hu := attainable_uniform i g f.U (by have := f.card; omega)
  let v : Voter i ((checkCost J K).eval i) :=
    ⟨f.U,_,f.card,verifyShift_build i hk J K g hg f.U f.p f.built⟩
  exact (hi g v).trans (add_le_add le_rfl (add_le_add ((verified_density i g f).trans hu) le_rfl))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
