import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlideTrim

/-! # Simulation on the transcript with incident products removed -/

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

local notation "Offsets" => Edge k → ℕ

noncomputable def trimGap (p : Fin m → Fin N) (j : Edge k) (f : (PairRows) → Bool)
    (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    unitDifference k j f (trimmed k p s (coarseView k d A s (integerBox k b x)))

omit [NeZero u] in
theorem trim_sim (p : Fin m → Fin N) (Y : ShortRows k D) (s : Secret k)
    (A : PairMasks) (e : Edge k → ℤ) (d : ℕ) :
    respond k (fun _ ↦ Y) s (trimmed k p s
      (coarseView k d (planShift k (fun _ ↦ Y) s e A) s e)) =
      changeUpper k (fun _ ↦ Y) (trimmed k p s (coarseView k d A s e)) := by
  apply Prod.ext
  · rfl
  funext j
  apply Prod.ext
  · rfl
  have hh : (planShift k (fun _ ↦ Y) s e A).2 j = A.2 j + (Y j).1 := rfl
  simp only [respond,trimmed,bumpBody,upperTranslate,deletePair,changeUpper,coarseView,
    hh,planValue,Int.cast_add,plain_sum_dot,dotProduct_add,
    show (planShift k (fun _ ↦ Y) s e A).1 = A.1 from rfl]
  abel

omit [NeZero u] in
theorem trim_commute (Y : ShortRows k D) (j : Edge k) (f : (PairRows) → Bool)
    (X : PairRows) :
    unitDifference k j f (changeUpper k (fun _ ↦ Y) X) =
      unitDifference k j (f ∘ changeUpper k (fun _ ↦ Y)) X := by
  have he : slide k (Pi.single j 1) (changeUpper k (fun _ ↦ Y) X) =
      changeUpper k (fun _ ↦ Y) (slide k (Pi.single j 1) X) := by
    simp [changeUpper,slide,offsetTable,add_assoc,add_comm]
  simp only [unitDifference,he,Function.comp_apply]

theorem trim_gap_eq (p : Fin m → Fin N) (j : Edge k) (f : (PairRows) → Bool)
    (d b : ℕ) (Y : ShortRows k D) :
    (𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
      unitDifference k j f (respond k (fun _ ↦ Y) s
        (trimmed k p s (coarseView k d A s (integerBox k b x))))) =
      trimGap k p j (f ∘ changeUpper k (fun _ ↦ Y)) d b := by
  unfold trimGap
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  symm
  apply Fintype.expect_equiv (planShift k (fun _ ↦ Y) s (integerBox k b x))
  intro A
  simp only [trim_sim,trim_commute]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
