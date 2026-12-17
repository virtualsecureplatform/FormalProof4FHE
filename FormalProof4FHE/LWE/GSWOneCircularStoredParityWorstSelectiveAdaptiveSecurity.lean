import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveAdaptiveTape

/-! # Adaptive recovery with the full public key and bounded choices of exceptional sets -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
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
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open scoped Classical
open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
local notation "V" => Fin D → R
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "I" => publicOnly k
local notation "ε" => (1/2:ℝ)^k
local notation "code" => (fun (C : CType) (s : Secret k) ↦ (binaryEmbed s ᵥ* C))

section
variable (f : Guess k) {T : Type} [Fintype T] (read : Batch k → T) {r : ℕ} (W : T → Plan k r)
    (g : T → Secret k) (hp : partialRead k (publicOnly k) read W)
    (hg : ∀ X, f (storeTranscript (native k) (n := dimension k) (p := publicSamples k) X) = g (read X))


include hp hg in
theorem rate_bound (hr : r+k ≤ N) (hm : Menu k W) : rate k I f ≤ fee k := by
  unfold rate game indexedGame
  simp only [Correction.Affine.Lossy.check]
  rw [PartialSearch.event]
  conv_rhs => rw [← expectation_const ($ᵗ HType) (fee k)]
  apply Span.mono_E
  intro H
  simp only [PartialSearch.event,probOutput_pure,apply_ite ENNReal.toReal,
    ENNReal.toReal_one,ENNReal.toReal_zero,true_eq_decide_iff]
  change (expectation ($ᵗ CType) fun C ↦ expectation Z fun E ↦
    expectation ($ᵗ AType) fun B ↦ expectation ($ᵗ Secret k) fun s ↦
    expectation err (hit k I f H C E B s)) ≤ _
  rw [swap ($ᵗ CType) Z]
  conv_rhs => rw [← expectation_const Z (fee k)]
  apply Span.mono_E
  intro E
  simp_rw [swap ($ᵗ AType) ($ᵗ Secret k),swap ($ᵗ AType) err,swap ($ᵗ Secret k) err]
  rw [swap ($ᵗ CType) err]
  conv_rhs => rw [← expectation_const err (fee k)]
  exact Span.mono_E _ fun e ↦ fixed k f read W g hp hg hr hm H E e

end
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem fee_small : negligible (fun j ↦ ENNReal.ofReal (fee j)) := by
  have h := scaled (rowPolynomial * 3) DiscreteGaussianTail.half_pow_negligible
  simpa only [fee, count, rowPolynomial_eval, Polynomial.eval_mul, Polynomial.eval_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, mul_assoc] using negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible h

variable {U : ℕ → Type} [∀ j, Fintype (U j)]
    (r : ℕ → ℕ)
    (obs : ∀ j, Batch j → U j) (G : ∀ j, U j → Plan j (r j))
    (decode : ∀ j, U j → Secret j)
    (hp : ∀ j, partialRead j (publicOnly j) (obs j) (G j))
    (B : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (hg : ∀ j X, F j (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X) =
      decode j (obs j X))


include hp hf hg in
theorem public_secure (hl : Hard size)
    (hr : ∀ᶠ j in Filter.atTop, r j + j ≤ dimension j)
    (hm : ∀ᶠ j in Filter.atTop, Menu j (G j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (transfer hl B publicOnly F hf) fee_small)
  filter_upwards [hr,hm] with j hj hu
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (rate_bound j (F j) (obs j) (G j) (decode j) (hp j) (hg j) hj hu))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
