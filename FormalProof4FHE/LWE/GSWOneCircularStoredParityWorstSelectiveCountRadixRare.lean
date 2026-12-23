import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixTangentRate

/-! # Isolating secrets with few effective tangent corrections -/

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

variable (G : Response k)


variable (s : Secret k)

open Tangent.Clique Interaction

variable (Q : Polynomial ℕ)
local notation "factor" => (((Q.eval k : ℕ) : ℝ) + 1)


def rareSecret : Prop :=
  (alternatives k f s (genuineRate k f s / factor)).card < 2^(charge k + k)

noncomputable def robustFraction :=
  if rareSecret k f s Q then (0:ℝ) else genuineRate k f s / factor

theorem enough_alternatives (hk : 31 ≤ k) :
    abundant k (tangentFamily k f) s (robustFraction k f s Q) := by
  unfold robustFraction
  split
  · have he : (Finset.univ.filter fun u ↦ (0:ℝ) ≤ linearAt k (tangentFamily k f u) s) =
        Finset.univ := by
      exact Finset.filter_true_of_mem fun u _ ↦ linear_pos k (tangentFamily k f u) s
    unfold abundant
    rw [he,Finset.card_univ]
    change 2^(charge k + k) ≤ Fintype.card (Fin N → Bool)
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    apply Nat.pow_le_pow_right (by decide)
    refine (charge_bound k hk).trans ?_
    have hn : N = 2 * scale k ^ 5 := by
      simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
    rw [hn]
    exact (Nat.pow_le_pow_right (by unfold scale; omega) (by decide : 4 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  next h =>
    unfold abundant
    rw [← alternatives_count]
    exact le_of_not_gt h

noncomputable def isolatedMass :=
  expectation secrets fun t ↦ if rareSecret k f t Q then genuineRate k f t else (0:ℝ)

noncomputable def commonMass :=
  expectation secrets fun t ↦ if rareSecret k f t Q then (0:ℝ) else genuineRate k f t

theorem rate_split (F : ∀ j, Guess j) :
    wins k (F k) = isolatedMass k (F k) Q + commonMass k (F k) Q := by
  rw [← genuine_average,isolatedMass,commonMass,← expectation_add]
  apply congrArg (expectation _)
  funext t
  split <;> simp

theorem common_eq :
    commonMass k f Q = (((Q+1).eval k : ℕ) : ℝ) *
      expectation secrets (fun t ↦ robustFraction k f t Q) := by
  rw [Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one]
  unfold commonMass expectation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [robustFraction]
  split
  · simp
  rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]

theorem common_secure (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (commonMass j (F j) Q)) := by
  simp_rw [common_eq]
  apply scaled
  refine abundance_secure hl (queryPoly B) (fun j ↦ tangentFamily j (F j))
    (fun j ↦ tangent_fits j _ B (hf j)) _ ?_
  filter_upwards [Filter.eventually_ge_atTop 31] with j hj
  exact fun t ↦ enough_alternatives j (F j) t Q hj

theorem circular_iff_rare (hl : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (isolatedMass j (F j) Q)) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hl
  rw [circular_iff_oneWay hn]
  constructor
  · intro h B F hf
    refine negligible_of_le ?_ (h B F hf)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [← genuine_average,isolatedMass]
    apply Span.mono_E
    intro t
    split
    · exact le_rfl
    rw [genuine_linear]
    exact linear_pos j _ _
  intro h B F hf
  simp_rw [fun j ↦ rate_split j Q F]
  exact negligible_ofReal_add (h B F hf) (common_secure Q hl B F hf)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
