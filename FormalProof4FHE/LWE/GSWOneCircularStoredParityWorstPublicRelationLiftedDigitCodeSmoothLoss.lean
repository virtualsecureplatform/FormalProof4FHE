import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothBlock

/-! # The genuine recovery event lost when replacing the shift -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto

open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "D" => size k - 1
local notation "Y" => Fin (D) → R
local notation "K" => (Fintype.card (Y) : ℝ)
local notation "M" => (2^k : ℕ)
local notation "B" => dimension k * narrowPrecision k

open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
variable (n : ℕ)
local notation "S" => Prediction.Bits n
local notation "W" => width k
local notation "AType" => Matrix (Fin (D)) (Fin (n+1)) R
local notation "V" => Fin (n+1) → R
local notation "X" => (AType) × (V)
local notation "Coins" => Fin n → Fin (M) × Fin (M)
local notation "Raw" => Fin n → Y
local notation "Out" => (Y) × R
local notation "lwe" => binary (D) (n+1) (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective (avg_close)
local notation "realX" => LearningWithErrors.distr lwe
local notation "randX" => LearningWithErrors.uniformDistr lwe
local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "err" => ProbComp.sampleIID (n+1) chi
local notation "src" => batch (modulus k) (D) (n+1) W
local notation "costL" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost shorter k

open Disclosure.Selective (codeWires)
open Correction.Affine (Secret)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
local notation "J" => Fin (size k)
local notation "CType" => Matrix (Fin N) J R
local notation "Z" => BatchTranscript R (D) (n+2)
local notation "wires" => batch (modulus k) (D) (n+2) W
variable {m : ℕ}
local notation "Ext" => Matrix (Fin m) J R
variable (π : Fin (dimension k) ≃ Fin (n+1) ⊕ Fin m)

open Disclosure.Selective
open Correction.Affine (Body)
open Correction.Affine.Digits.Feedback (Plan)
local notation "L" => Prediction.Bits k
local notation "HType" => Matrix J (Fin (count k)) R
local notation "A0" => Matrix (Fin N) (Fin (count k)) R

variable (a : Fin m) (u : Prediction.Bits k → Fin m → Bool) (b : Prediction.Bits k → Bool)
variable (r : Fin k → Fin (dimension k))


variable (p : Plan k) (g : MatrixReader k)
variable (H : Matrix (Fin (size k)) (Fin (count k)) (ZMod (modulus k)))
variable (E : Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))) (e : Body k)

noncomputable def decodeAt (v : Secret k) : Finder k :=
  fun C ↦ g (matrixInput k p (π.symm (.inr a)) C v H E e)

noncomputable def recovered (x : L) (s : S) (C : CType) :=
  let t := secretRows k n π (u x) (b x) s
  decodeAt k n π a p g H E e t (plantRow k (π.symm (.inr a)) t C) = t

noncomputable def recoveryRate :=
  expectation ($ᵗ L) fun x ↦ expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ S) fun s ↦
    if recovered k n π a u b p g H E e x s C then (1:ℝ) else 0

noncomputable def lostRate (v : Secret k) :=
  expectation ($ᵗ L) fun x ↦ expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ S) fun s ↦
    let t := secretRows k n π (u x) (b x) s
    let C' := plantRow k (π.symm (.inr a)) t C
    if recovered k n π a u b p g H E e x s C ∧
      matchesBlock k r (decodeAt k n π a p g H E e v) x C' = false then (1:ℝ) else 0

theorem loss_bounds (v : Secret k) :
    lostRate k n π a u b r p g H E e v ≤ recoveryRate k n π a u b p g H E e ∧
    recoveryRate k n π a u b p g H E e ≤ lostRate k n π a u b r p g H E e v +
      blockRate k n π a u b r (decodeAt k n π a p g H E e v) := by
  constructor
  · unfold lostRate recoveryRate
    apply Span.mono_E
    intro x
    apply Span.mono_E
    intro C
    apply Span.mono_E
    intro s
    dsimp only
    by_cases h : recovered k n π a u b p g H E e x s C <;> simp [h]
    split <;> norm_num
  unfold recoveryRate lostRate blockRate plantedValue
  rw [← expectation_add]
  apply Span.mono_E
  intro x
  rw [← expectation_add]
  apply Span.mono_E
  intro C
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  dsimp only
  cases h : matchesBlock k r (decodeAt k n π a p g H E e v) x
    (plantRow k (π.symm (.inr a)) (secretRows k n π (u x) (b x) s) C) <;>
    simp
  split <;> norm_num

theorem residual (hl : Hard shorter) (t : ℕ → ℕ) (hn : ∀ i, reserve i ≤ t i)
    (hu : ∀ i, t i + 1 ≤ dimension i) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ (k m : ℕ) (π : Fin (dimension k) ≃ Fin (t k+1) ⊕ Fin m) (a : Fin m)
        (u : Prediction.Bits k → Fin m → Bool) (b : Prediction.Bits k → Bool)
        (r : Fin k → Fin (dimension k)) (p : Plan k) (g : MatrixReader k)
        (H : Matrix (Fin (size k)) (Fin (count k)) (ZMod (modulus k)))
        (E : Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k)))
        (e : Body k) (v : Secret k),
        (∀ x, u x a = true) → Reads k g (P.eval k) →
        recoveryRate k (t k) π a u b p g H E e ≤
          lostRate k (t k) π a u b r p g H E e v + ε k := by
  obtain ⟨ε,hε,h⟩ := block_secure hl t hn hu (feedPoly+P)
  refine ⟨ε,hε,?_⟩
  intro i m π a u b r p g H E e v ha hg
  exact (loss_bounds i (t i) π a u b r p g H E e v).2.trans
    (add_le_add le_rfl (h i m π a u b r _ ha (trial_finder i p _ v g H E e P hg)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
