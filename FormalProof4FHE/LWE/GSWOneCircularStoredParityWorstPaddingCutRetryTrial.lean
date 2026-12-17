import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRemixSecurity

/-! # A single product equation with permission to decline -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


structure Trial (l : ℕ) where
  accept : Batch l → Bool
  answer : Batch l → Equation k

def observation (s : Secret l) (A : Pad l) (e : Err) : Batch l :=
  (A,binaryEmbed s ᵥ* A + e)

def accurate (h : Room) (j : Edge k) (s : Secret l) (y : Equation k) :=
  (mag (residual k (liftBits k h s) (productBit k (liftBits k h s) j) y)).natAbs ≤ tolerance k

def fails (h : Room) (j : Edge k) (F : TrialRow) (s : Secret l) (A : Pad l) :=
  ∃ e : Err, (∀ i, (mag (e i)).natAbs ≤ narrowPrecision l) ∧
    ¬ accurate k h j s (F (observation s A e))

noncomputable def risk (h : Room) (j : Edge k) (F : TrialRow) :=
  𝔼 s, 𝔼 A, flag (fails k h j F s A)

def wrong (h : Room) (j : Edge k) (f : Trial k l) (s : Secret l) (A : Pad l) :=
  ∃ e : Err, (∀ i, (mag (e i)).natAbs ≤ count l * narrowPrecision l) ∧
    f.accept (observation s A e) = true ∧
    ¬ accurate k h j s (f.answer (observation s A e))

def misses (h : Room) (j : Edge k) (f : Trial k l) (s : Secret l) (A : Pad l) :=
  ∃ e : Err, (∀ i, (mag (e i)).natAbs ≤ count l * narrowPrecision l) ∧
    ¬ (f.accept (observation s A e) = true ∧
      accurate k h j s (f.answer (observation s A e)))

noncomputable def penalty (h : Room) (j : Edge k) (f : Trial k l) (p : ℝ) (s : Secret l) :=
  max (𝔼 A, flag (wrong k h j f s A)) ((𝔼 A, flag (misses k h j f s A)) - (1-p))

noncomputable def replace (f : Trial k l) (F : TrialRow) (c : Tape) (X : Batch l) :=
  if f.accept (Recycle.recycle X c) then f.answer (Recycle.recycle X c) else F X

def lossEvent (h : Room) (j : Edge k) (f : Trial k l) (F : TrialRow)
    (s : Secret l) (A B : Pad l) :=
  if fails k h j F s A then misses k h j f s B else wrong k h j f s B

theorem ideal_step (h : Room) (j : Edge k) (f : Trial k l) (F : TrialRow)
    (p : ℝ) (s : Secret l) (A : Pad l) :
    (𝔼 B, flag (lossEvent k h j f F s A B)) ≤
      (1-p)*flag (fails k h j F s A) + penalty k h j f p s := by
  by_cases he : fails k h j F s A
  · simp only [lossEvent,ite_eq_left he,show flag (fails k h j F s A) = 1 by simp [flag,he],mul_one]
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  simp only [lossEvent,ite_eq_right he,show flag (fails k h j F s A) = 0 by simp [flag,he],
    mul_zero,zero_add]
  exact le_max_left _ _

end Mini.Remix.Roll

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
