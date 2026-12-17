import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlideCriterion

/-! # Removing all products incident to chosen coordinates -/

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

noncomputable def trimmed (p : Fin m → Fin N) (s : Secret k) (X : PairRows) :=
  bumpBody k (deletePair k s X) (othersPattern k p s)

omit [NeZero u] in
theorem trimmed_restore (p : Fin m → Fin N) (s : Secret k) (X : PairRows) :
    respond k (fun _ ↦ spokeRow k p (readPins k p s)) s (trimmed k p s X) = X := by
  refine Eq.trans ?_ (spoke_restore k p s X)
  apply Prod.ext
  · rfl
  funext j
  apply Prod.ext
  · rfl
  simp only [trimmed,spokeBase,respond,bumpBody,upperTranslate,planValue]
  abel

noncomputable def guessedTable (p : Fin m → Fin N) (v : Fin m → Bool)
    (R : Edge k → Fin m → Z) : ShortRows k D :=
  fun j ↦ ((spokeRow k p v j).1 + (pinRandom k p v R j).1,
    (spokeRow k p v j).2 + (pinRandom k p v R j).2)

noncomputable def unitDifference (j : Edge k) (f : (PairRows) → Bool) (X : PairRows) : ℝ :=
  flag (f X = true) - flag (f (slide k (Pi.single j 1) X) = true)

omit [NeZero u] in
theorem unit_cancel (j : Edge k) (f : (PairRows) → Bool)
    (p : Fin m → Fin N) (v : Fin m → Bool) (s : Secret k) (X : PairRows) :
    (𝔼 R, unitDifference k j f
      (respond k (fun _ ↦ guessedTable k p v R) s (trimmed k p s X))) =
      if v = readPins k p s then unitDifference k j f X else 0 := by
  let Y := trimmed k p s X
  let P : LowPlan k u := fun _ ↦ spokeRow k p v
  have he (R) : respond k (fun _ ↦ guessedTable k p v R) s Y =
      upperTranslate k Y (pinNoise k p v s R + planValue k P Y.1 s) :=
    offset_respond k P p v R s Y
  by_cases hv : v = readPins k p s
  · rw [ite_eq_left hv]
    have hm (R) : respond k (fun _ ↦ guessedTable k p v R) s Y = X := by
      rw [he,hv,pin_noise_zero,zero_add]
      subst v
      exact trimmed_restore k p s X
    change (𝔼 R, unitDifference k j f (respond k (fun _ ↦ guessedTable k p v R) s Y)) = _
    simp only [hm,Finset.expect_const Finset.univ_nonempty]
  rw [ite_eq_right hv]
  let y := planValue k P Y.1 s
  let t : Edge k → Z := fun a ↦ (((Pi.single j 1 : Edge k → ℕ) a) : Z)
  let F := fun w ↦ flag (f (upperTranslate k Y w) = true)
  have hh (w) : slide k (Pi.single j 1) (upperTranslate k Y w) =
      upperTranslate k Y (w+t) := by
    simp [slide,changeUpper,offsetTable,upperTranslate,t,add_assoc]
  change (𝔼 R, unitDifference k j f (respond k (fun _ ↦ guessedTable k p v R) s Y)) = 0
  simp only [he,unitDifference,hh,add_assoc,Finset.expect_sub_distrib]
  exact sub_eq_zero.mpr ((pin_noise_blind k p v s hv y F).trans
    (pin_noise_blind k p v s hv (y+t) F).symm)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
