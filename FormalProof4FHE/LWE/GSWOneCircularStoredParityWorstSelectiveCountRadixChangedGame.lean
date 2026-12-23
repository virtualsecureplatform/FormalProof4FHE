import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixSecretCover

/-! # Successful recovery requiring large changes in the decoded bits -/

open OracleComp Matrix FormalProof4FHE.LWE
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (RecursiveQuadraticParameters.narrow k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)

open Correction.Affine.Lossy.Gates
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open GSWMixedStoredView
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
open Correction.Affine.Rigidity.Public (swap)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "secrets" => ($ᵗ Secret k)
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "sig" => signal (native k) (publicSamples k)
attribute [local instance] response_dim

open Tangent.Clique (guessAt)
open Interaction (Groups)
variable (s : Secret k) (C : Seed k) (m : ℕ)
variable (G : Secret k → Response k)

open IntervalCover.Circuit.Gates.Validation (interval select)
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
open Fragile (distance)
local notation "w" => width k
variable (d : ℕ)

variable (J : Secret k → Finset (Secret k))
variable (Q : Polynomial ℕ)
variable (U : Secret k → Groups (dimension k))
variable (a : ℕ)
open GSWQuadraticPreimageGSW
open Fragile (pairAt certifies)
local notation "g" => native k
local notation "PP" => publicSamples k
variable (A : Table k) (e : Body k)


noncomputable def sparseMass :=
  expectation secrets fun t ↦ expectation ($ᵗ AType) fun X ↦ expectation err fun b ↦
    if distance k (onActual k f t X b) t ≤ a ∧ sparseCertificate k f t d Q U X b
      then (1:ℝ) else 0

theorem sparse_mass_secure (hl : Hard size) (B : Polynomial ℕ)
    (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (r h : ℕ → ℕ) (V : ∀ j, Secret j → Groups (dimension j))
    (hr : ∀ᶠ j in Filter.atTop, r j + h j ≤ size j)
    (hv : ∀ᶠ j in Filter.atTop, ∀ t, needed j ≤ (V j t).card) :
    negligible (fun j ↦ ENNReal.ofReal (sparseMass j (F j) (r j) Q (V j) (h j))) := by
  refine negligible_of_le ?_ (stable_secure Q hl B F hf r h V hr hv)
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold sparseMass stableRate
  apply Span.mono_E
  intro t
  apply Span.mono_E
  intro X
  apply Span.mono_E
  intro b
  split
  next he => rw [ite_eq_left (sparse_stable j _ _ _ _ _ _ _ _ he.1 he.2)]
  split <;> norm_num

def changes (X : Table k) (b : Body k) : Prop :=
  Q.eval k * retainedCount k f s D (blockChoices k U) X b < 2^(U s).card

noncomputable def changedWins :=
  expectation secrets fun t ↦ expectation ($ᵗ AType) fun X ↦ expectation err fun b ↦
    if onActual k f t X b = t ∧ changes k f t Q U X b then (1:ℝ) else 0

theorem changes_split (F : ∀ j, Guess j) :
    wins k (F k) = changedWins k (F k) Q U +
      persistsRate k (F k) D (blockChoices k U) Q 0 := by
  rw [← genuine_average,changedWins,persistsRate,← expectation_add]
  apply congrArg (expectation _)
  funext t
  rw [← expectation_add]
  apply congrArg (expectation _)
  funext X
  rw [← expectation_add]
  apply congrArg (expectation _)
  funext b
  have hh (y : Secret k) : distance k y t ≤ 0 ↔ y = t := by
    simp only [distance,Nat.le_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff,
      Finset.mem_univ,true_implies,not_not]
    exact funext_iff.symm
  change (if onActual k (F k) t X b = t then (1:ℝ) else 0) = _
  simp only [persists,changes,choices_card,hh]
  split_ifs <;> grind

theorem circular_iff_changes (hl : Hard size)
    (V : ∀ j, Secret j → Groups (dimension j))
    (hv : ∀ᶠ j in Filter.atTop, ∀ t, needed j ≤ (V j t).card) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (changedWins j (F j) Q (V j))) := by
  rw [StoredParity.Circuit.circular_iff_oneWay
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
      (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl)]
  constructor
  · intro h B F hf
    refine negligible_of_le ?_ (h B F hf)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [changes_split j Q (V j) F]
    apply le_add_of_nonneg_right
    unfold persistsRate
    repeat' (apply nonneg_mean; intro)
    split <;> norm_num
  intro h B F hf
  simp_rw [fun j ↦ changes_split j Q (V j) F]
  refine negligible_ofReal_add (h B F hf)
    (persists_secure Q hl B F hf size (fun _ ↦ 0) (fun j ↦ blockChoices j (V j)) ?_)
  filter_upwards [hv,Filter.eventually_ge_atTop 3] with j hj hk
  exact fun t ↦ choices_budget j _ _ _ hk (by simp) (hj t)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
