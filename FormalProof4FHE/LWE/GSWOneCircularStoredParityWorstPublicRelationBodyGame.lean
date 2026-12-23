import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyList

/-! # A common SIS check before and after hiding one bit in each public body -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open ErrorBits (parity parity_val)
local notation "vec" => Fin pub → R

open PublicRelation.System (Algorithm tailVec complete FitsAll complete_gates)

theorem residual_eq (X : Batch k) (H : Seeds k) (A : Padding k) (e : vec) :
    (Matrix.of (instanceOf k s X H A))ᵀ *ᵥ witness k e =
      (Matrix.of H)ᵀ *ᵥ (errors k s X - e) := by
  funext j
  rw [mulVec,mulVec,dotProduct,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [witness,instanceOf,assemble,syndrome,vecMul,dotProduct,mul_comm]
  change (∑ i, H i j * errors k s X i) + (∑ i, e i * -H i j) =
    ∑ i, H i j * (errors k s X i - e i)
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  simp [mul_comm,sub_eq_add_neg]

variable (G : Algorithm k)

def proposal (X : Batch k) := tailVec k (G (save X))

noncomputable def trial (X : Batch k) :=
  expectation ($ᵗ Seeds k) fun H ↦ expectation ($ᵗ Padding k) fun A ↦
    if solves k (instanceOf k s X H A) (witness k (proposal k G X)) then (1:ℝ) else 0

noncomputable def full :=
  expectation ($ᵗ Secret k) fun t ↦ expectation (key t) (trial k t G)

theorem trial_upper (X : Batch k) :
    trial k s G X ≤ (if ErrorBits.matchesErrors k G s X then (1:ℝ) else 0) + (1/2:ℝ)^N := by
  by_cases h : ErrorBits.matchesErrors k G s X
  · rw [ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    conv_rhs => rw [← expectation_const ($ᵗ Seeds k) (1:ℝ)]
    exact Span.mono_E _ fun H ↦ (event_range ($ᵗ Padding k)
      (fun A ↦ solves k (instanceOf k s X H A) (witness k (proposal k G X)))).2
  rw [ite_eq_right h,zero_add]
  have hn : errors k s X - proposal k G X ≠ 0 := by
    intro he
    apply h
    intro j
    change parity k (proposal k G X j) = _
    rw [← sub_eq_zero.mp he]
    simp [errors,System.remVec,Rigidity.canonical]
  refine le_trans ?_ (collision k _ hn)
  apply Span.mono_E
  intro H
  conv_rhs => rw [← expectation_const ($ᵗ Padding k)
    (if (Matrix.of H)ᵀ *ᵥ (errors k s X - proposal k G X) = 0 then (1:ℝ) else 0)]
  apply Span.mono_E
  intro A
  split
  next he =>
    have hu := he.2.2
    rw [residual_eq] at hu
    rw [ite_eq_left hu]
  split <;> norm_num

theorem full_upper :
    full k G ≤ ErrorBits.prediction k G + (1/2:ℝ)^k := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have ht : scale k ^ 1 ≤ scale k ^ 5 :=
    Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
  rw [pow_one] at ht
  have hk : k ≤ N := by unfold scale at *; omega
  refine le_trans ?_ (add_le_add_right (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk) _)
  rw [ErrorBits.prediction,← expectation_const ($ᵗ Secret k) ((1/2:ℝ)^N),← expectation_add]
  apply Span.mono_E
  intro t
  rw [← expectation_const (key t) ((1/2:ℝ)^N),← expectation_add]
  exact Span.mono_E _ (trial_upper k t G)

theorem full_lower (f : Guess k) : wins k f ≤ full k (complete k f) := by
  rw [full,mean_score]
  apply Span.mono_E
  intro t
  rw [Worst.score,chance,← RandomCheck.indicator,expectation_map]
  unfold expectation
  apply Finset.sum_le_sum
  intro X _
  by_cases hx : X ∈ support (key t)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split
    next h =>
      have he : proposal k (complete k f) X = errors k t X := by
        funext j
        simp only [proposal,complete,tailVec,raw,readView_storeTranscript,System.extend,
          Sum.elim_inr,liftGuess,h,System.remVec,one_smul,errors]
      simp only [trial,he,ite_eq_left (witness_valid k t X hx _ _),expectation_const,le_refl]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> norm_num))
  simp [probOutput_eq_zero_of_not_mem_support hx]

def FullSecure :=
  ∀ (B : Polynomial ℕ) (F : ∀ n, Algorithm n), (∀ n, FitsAll n (F n) (B.eval n)) →
    negligible (fun n ↦ ENNReal.ofReal (full n (F n)))

theorem circular_iff_full (hl : Hard dimension) : Circular ↔ FullSecure := by
  constructor
  · intro hc B F hf
    exact negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (full_upper n (F n)))
      (negligible_ofReal_add ((ErrorBits.circular_iff_errors hl).mp hc B F hf)
        DiscreteGaussianTail.half_pow_negligible)
  intro h
  apply (circular_iff_oneWay hl).mpr
  intro B F hf
  exact negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (full_lower n (F n)))
    (h (System.cost B) (fun n ↦ complete n (F n)) (fun n ↦ complete_gates n _ B (hf n)))


open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

/-- Replacing a full-key proposal by any short nonzero relation is enough.
The projection and padding may be used by the replacement circuit. -/
def Transfer :=
  ∀ (B : Polynomial ℕ) (G : ∀ n, Algorithm n),
    (∀ n, FitsAll n (G n) (B.eval n)) →
    ∃ (P Q : Polynomial ℕ) (F : ∀ n, Family n) (δ : ℕ → ℝ),
      (∀ n u X, fits n (F n u X) (P.eval n)) ∧
      negligible (fun n ↦ ENNReal.ofReal (δ n)) ∧
      ∀ᶠ n in Filter.atTop, full n (G n) ≤
        ((Q.eval n : ℕ) : ℝ) * success n (F n) + δ n

theorem circular_of_transfer (hl : Hard dimension) (ht : Transfer) : Circular := by
  apply (circular_iff_full hl).mpr
  intro B G hg
  obtain ⟨P,Q,F,δ,hf,hd,hr⟩ := ht B G hg
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (scaled Q (secure hl P F hf)) hd)
  filter_upwards [hr] with n hn
  exact ENNReal.ofReal_le_ofReal hn

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit
