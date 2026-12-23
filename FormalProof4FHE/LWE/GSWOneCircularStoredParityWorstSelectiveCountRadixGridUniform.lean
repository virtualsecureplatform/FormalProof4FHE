import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixGridJoint

/-! # Matrix marginal of the rounded SIS experiment -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)

local notation "J" => (2 * radius k)
local notation "Z" => ZMod (2 * radius k)
local notation "U" => (Fin M → Z)
local notation "V" => (Fin M → Fin W)
local notation "wide" => wideRadius k
local notation "idealNoise" => ProbComp.sampleIID M (UniformInterval.draw (modulus k) wide)
local notation "cost₀" => GSWOneCircular.overhead M k

attribute [local instance] unit_modulus
open Correction.Affine.Rigidity.Public (swap)


variable (i : Fin (dimension k)) (z : Fin (count k) → ZMod (2 * radius k))

local notation "secrets" => ($ᵗ Secret k)
local notation "masks" => ($ᵗ (A₀))


theorem hidden_distance (hk : 1 ≤ k) (P : (SmallBatch) → Prop) :
    |(expectation ($ᵗ U) fun b ↦ expectation masks fun A ↦
        if P (hideGrid k s b (roundedKey k s A)) then (1:ℝ) else 0) -
      (expectation (smallKey k s) fun X ↦ if P X then (1:ℝ) else 0)| ≤
      cost₀ + (if s = (fun _ ↦ false) then (1:ℝ) else 0) := by
  have hd := dyadic_distance k s P
  by_cases h : ∃ j, s j = true
  · simp only [hideGrid,dite_eq_left h]
    rw [dither_law k s h.choose hk h.choose_spec (fun X ↦ if P X then (1:ℝ) else 0),
      abs_sub_comm]
    exact hd.trans (le_add_of_nonneg_right (by split <;> norm_num))
  have hs : s = fun _ ↦ false := by
    funext j
    exact Bool.eq_false_iff.mpr (fun he ↦ h ⟨j,he⟩)
  simp only [hideGrid,dite_eq_right h,expectation_const,ite_eq_left hs]
  have ha := event_range masks (fun A ↦ P (roundedKey k s A))
  have hb := event_range (smallKey k s) P
  refine le_trans ?_ (le_add_of_nonneg_left ((abs_nonneg _).trans hd))
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ hb.1 |>.trans ha.2,
    sub_le_self _ ha.1 |>.trans hb.2⟩

theorem grid_distance (hk : 1 ≤ k) (P : Columns k → Prop) :
    |gridExperiment k (fun C _ ↦ P C) -
      (expectation (liftedChallenge k) fun C ↦ if P C then (1:ℝ) else 0)| ≤
      cost₀ + (1/2:ℝ)^k := by
  have ha : (expectation secrets fun t ↦ if t = (fun _ ↦ false) then (1:ℝ) else 0) ≤
      (1/2:ℝ)^k := by
    have hn := dim_large k
    rw [SquaredBias.expectation_uniform_eq_sum_div]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Secret,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  simp only [gridExperiment,liftedChallenge,lowProjected,Span.bind_E,expectation_pure]
  refine (abs_average _ _ _).trans ?_
  conv_rhs => rw [← expectation_const ($ᵗ LowSeed k) (cost₀ + _)]
  apply Span.mono_E
  intro H
  refine (abs_average _ _ _).trans (le_trans ?_ (add_le_add le_rfl ha))
  rw [← expectation_const secrets cost₀,← expectation_add]
  apply Span.mono_E
  intro a
  rw [swap (smallKey k a)]
  refine (abs_average _ _ _).trans ?_
  conv_rhs => rw [← expectation_const ($ᵗ Columns k) (cost₀ + _)]
  apply Span.mono_E
  intro C
  exact hidden_distance k a hk (fun X ↦ P (gridMatrix k H X C))


noncomputable def matrixEvent (P : Columns k → Prop) (C : Columns k) : ProbComp Bool :=
  pure (decide (P C))

theorem matrixEvent_eq (P : Columns k → Prop) (μ : ProbComp (Columns k)) :
    Pr[= true | μ >>= matrixEvent k P].toReal =
    expectation μ (fun C ↦ if P C then (1:ℝ) else 0) := by
  rw [PartialSearch.event]
  apply congrArg (expectation _)
  funext C
  simp only [matrixEvent,← RandomCheck.indicator,expectation_pure,decide_eq_true_eq]

theorem grid_uniform (P : ∀ j, Columns j → Prop) :
    negligible (fun j ↦ ENNReal.ofReal
      |gridExperiment j (fun C _ ↦ P j C) -
        (expectation ($ᵗ Columns j) fun C ↦ if P j C then (1:ℝ) else 0)|) := by
  have hu := lifted_uniform (fun j ↦ matrixEvent j (P j))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add GSWOneCircular.native_overhead_negligible
      DiscreteGaussianTail.half_pow_negligible) hu)
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  apply ENNReal.ofReal_le_ofReal
  unfold ProbComp.boolDistAdvantage
  rw [matrixEvent_eq,matrixEvent_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add (grid_distance j hj (P j)) le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
