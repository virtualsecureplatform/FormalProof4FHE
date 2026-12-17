import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixRare

/-! # Arbitrary conditional distributions of mismatch sets -/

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

abbrev MismatchLaw (j : ℕ) := Secret j → Groups (dimension j) → ℝ
variable (p : MismatchLaw k)

structure DiffuseLaw : Prop where
  pos : ∀ t T, 0 ≤ p t T
  total : ∀ t, ∑ T, p t T = 1
  cap : ∀ t T, p t T ≤ 1 / (2:ℝ)^(charge k + k)

noncomputable def mixedAt := ∑ T, p s T * mismatchRate k f s T
noncomputable def mixedRate := expectation secrets (fun t ↦ mixedAt k f t p)

theorem mixture_point (hp : DiffuseLaw k p) :
    mixedAt k f s p ≤ differenceAt k (tangentFamily k f) s
        (worstIndex k (tangentFamily k f) s) + pool k (tangentFamily k f) s /
          (2:ℝ)^(charge k + k) := by
  let F := tangentFamily k f
  let a := differenceAt k F s (worstIndex k F s)
  have he : (∑ T, p s T * a) = a := by rw [← Finset.sum_mul,hp.total,one_mul]
  have hb : pool k F s = ∑ T, packedAt k (F (guessAt s T)) s :=
    (Fintype.sum_equiv (guessAt s) _ _ (fun _ ↦ rfl)).symm
  change _ ≤ a + pool k F s / _
  rw [hb,← he,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro T _
  have hd := index_max k F s (guessAt s T)
  have hm : mismatchRate k f s T ≤ a + packedAt k (F (guessAt s T)) s := by
    rw [← mismatch_linear]
    exact sub_le_iff_le_add.mp hd
  refine (mul_le_mul_of_nonneg_left hm (hp.pos s T)).trans ?_
  rw [mul_add]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_right (hp.cap s T) (packed_pos k _ _)).trans
    (by rw [one_div,div_eq_inv_mul])

theorem mixture_bound (hp : DiffuseLaw k p) :
    mixedRate k f p ≤ |linearRate k (selected k (tangentFamily k f)) -
      packedRate k (selected k (tangentFamily k f))| + (1/2:ℝ)^k := by
  let F := tangentFamily k f
  refine (Span.mono_E secrets (fun t ↦ mixture_point k f t p hp)).trans ?_
  rw [expectation_add]
  refine add_le_add (spread_bound k F) ?_
  have he : (expectation secrets fun t ↦ pool k F t / (2:ℝ)^(charge k + k)) =
      expectation secrets (pool k F) / (2:ℝ)^(charge k + k) := by
    unfold expectation
    simp only [← mul_div_assoc,Finset.sum_div]
  rw [he]
  refine (div_le_div_of_nonneg_right (pool_bound k F) (by positivity)).trans ?_
  rw [pow_add,div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem mixture_secure (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j, Fits j (F j) (B.eval j))
    (P : ∀ j, MismatchLaw j) (hp : ∀ᶠ j in Filter.atTop, DiffuseLaw j (P j)) :
    negligible (fun j ↦ ENNReal.ofReal (mixedRate j (F j) (P j))) := by
  have ht := linear_transfer hl (queryPoly B) (fun j ↦ selected j (tangentFamily j (F j)))
    (fun j t ↦ tangent_fits j _ B (hf j) (worstIndex j (tangentFamily j (F j)) t))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hp] with j hj
  exact ENNReal.ofReal_le_ofReal (mixture_bound j (F j) _ hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
