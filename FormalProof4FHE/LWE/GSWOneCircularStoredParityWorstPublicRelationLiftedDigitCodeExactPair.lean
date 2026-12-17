import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodePaired

/-! # Exact recovery of the two planted openings under binary LWE at cubic dimension -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



noncomputable def rightAnswer (f : Guess k) : Trial k := fun H E e C s ↦
  if predict k f H E e s C = s then 1 else 0

theorem baseline_eq (f : Guess k) :
    baseline k (rightAnswer k f) = modularRate k (aligned k f) := by
  rw [correct_eq]
  rfl

theorem paired_decay (J : ∀ j, Trial j) (hj : ∀ j H E e C s, |J j H E e C s| ≤ 1)
    (hp : negligible (fun j ↦ ENNReal.ofReal (paired j (J j)))) :
    negligible (fun j ↦ ENNReal.ofReal (baseline j (J j))) := by
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (le_abs_self _))
    (SearchFiber.decay_of_square _ (fun j ↦ abs_nonneg (baseline j (J j))) ?_)
  refine negligible_of_le ?_ (negligible_ofReal_add hp DiscreteGaussianTail.half_pow_negligible)
  intro j
  rw [sq_abs]
  exact ENNReal.ofReal_le_ofReal (paired_lower j _ (hj j))

theorem baseline_decay (J : ∀ j, Trial j)
    (hj : ∀ j H E e C s, J j H E e C s = 0 ∨ J j H E e C s = 1)
    (hp : negligible (fun j ↦ ENNReal.ofReal (baseline j (J j)))) :
    negligible (fun j ↦ ENNReal.ofReal (paired j (J j))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (paired_upper j _ (hj j)))
    (negligible_ofReal_add (negligible_ofReal_add hp hp) DiscreteGaussianTail.half_pow_negligible)

theorem circular_iff_modular (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (modularRate j (aligned j (F j)))) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    Tangent.Clique.Direct.Reorder.Block.fits hl)]
  constructor
  · intro hw B F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (recover_transfer hl B F hf) (hw B F hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  intro h B F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (recover_transfer hl B F hf) (h B F hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)

theorem circular_iff_paired (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (paired j (rightAnswer j (F j)))) := by
  rw [circular_iff_modular hl]
  constructor
  · intro hc B F hf
    apply baseline_decay
    · intros; unfold rightAnswer; split <;> simp
    simp_rw [baseline_eq]
    exact hc B F hf
  intro hp B F hf
  have h := paired_decay _ (fun j H E e C s ↦ by
    unfold rightAnswer; split <;> norm_num) (hp B F hf)
  simp_rw [baseline_eq] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
