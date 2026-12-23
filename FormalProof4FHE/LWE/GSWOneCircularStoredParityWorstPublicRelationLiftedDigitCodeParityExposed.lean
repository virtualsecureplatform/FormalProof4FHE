import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeParityClass
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteWord
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Parity hardness with a disclosed class and a hidden LWE column -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Parity (walsh bitSign flipBy)
open Fragile (agreesSign vote_wrong)

variable {n : ℕ}

open IntervalCover.Circuit.Gates.Validation (vote_size vote_bound votePoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Disclosure.Selective.Counts
open FormalProof4FHE.BlockBinary
open Filter
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "Mat" => Matrix (Fin (scale k)) (Fin N) R
local notation "U" => Secret k
local notation "draw" => ($ᵗ Mat)

open Disclosure.Selective
open Triangle.FreeMask.Extract (size)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Digits.Feedback (Plan)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
local notation "CType" => Matrix (Fin N) (Fin (size k)) R
local notation "Q" => (Fintype.card (Fin (size k) → R) : ℝ)
local notation "HType" => Matrix (Fin (size k)) (Fin (count k)) R
local notation "AType" => Matrix (Fin N) (Fin (count k)) R
local notation "Z" => matrixErrorSampler N (count k) (RecursiveQuadraticParameters.narrow k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)

variable (T : Finset (Fin (dimension k))) (j : Fin (dimension k))

noncomputable def chargeClass (S : Finset (Secret k)) (p : ℕ) (g : Test k) (C : CType) :=
  if partialHeavy k T j p g C then weight k S C else 0

theorem class_bound (hj : j ∉ T) (S : Finset (Secret k)) (hs : balanced k T j S)
    (p : ℕ) (g : Test k) :
    hiddenMean k T (chargeClass k T j S p g) ≤ Real.sqrt (6 * partialRate k T j p g) := by
  let m := hiddenMean k T (chargeClass k T j S p g)
  have he (C : CType) :
      (12 * m) * chargeClass k T j S p g C ≤
        m^2 * weight k S C ^ 2 + 36 * (if partialHeavy k T j p g C then (1:ℝ) else 0) := by
    unfold chargeClass
    split
    · nlinarith only [sq_nonneg (m * weight k S C - 6)]
    simp only [mul_zero,add_zero]
    positivity
  have hu := hidden_mono k T he
  rw [hidden_factor,hidden_add,hidden_factor,hidden_factor] at hu
  have hb : m^2 ≤ 6 * partialRate k T j p g := by
    change (12*m)*m ≤ _ + 36 * partialRate k T j p g at hu
    linarith only [hu,mul_le_mul_of_nonneg_left (class_square k T j hj S hs) (sq_nonneg m)]
  exact (le_abs_self m).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb)

variable {I : Type} [Fintype I] [DecidableEq I]

def fiber (tag : Secret k → I) (x : I) :=
  (side k j true).filter fun t ↦ tag t = x

def admissible (tag : Secret k → I) :=
  (Fintype.card I : ℝ) ≤ Q ∧ ∀ x, balanced k T j (fiber k j tag x)

noncomputable def exposed (tag : Secret k → I) (p : ℕ) (G : I → Test k) (C : CType) :=
  (∑ x, chargeClass k T j (fiber k j tag x) p (G x) C) / Q

theorem exposed_bound (hj : j ∉ T) (tag : Secret k → I)
    (ha : admissible k T j tag) (p : ℕ) (G : I → Test k) {ε : ℝ}
    (he : ∀ x, partialRate k T j p (G x) ≤ ε) :
    hiddenMean k T (exposed k T j tag p G) ≤ Real.sqrt (6 * ε) := by
  unfold exposed
  simp only [div_eq_inv_mul]
  rw [hidden_factor,hidden_sum k T _ (fun x ↦ chargeClass k T j (fiber k j tag x) p (G x))]
  rw [inv_mul_le_iff₀ (by positivity : 0 < Q)]
  have hx (x : I) : hiddenMean k T (chargeClass k T j (fiber k j tag x) p (G x)) ≤
      Real.sqrt (6 * ε) :=
    (class_bound k T j hj _ (ha.2 x) p (G x)).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (he x) (by norm_num)))
  refine (Finset.sum_le_sum (fun x _ ↦ hx x)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ha.1 (Real.sqrt_nonneg _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.ParityList
