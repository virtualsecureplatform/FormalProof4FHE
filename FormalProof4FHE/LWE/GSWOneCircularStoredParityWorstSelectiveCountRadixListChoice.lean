import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixListPool

/-! # Averaging arbitrary tangent choices with a list of accepted secrets -/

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

variable (J : Secret k → Finset (Secret k))

noncomputable def listChoice : Response k := fun t ↦ G t (worstIndex k (G t) t)

noncomputable def listAt : ℝ :=
  (∑ T ∈ J s, linearAt k (G s T) s) / ((J s).card : ℝ)

noncomputable def listRate := expectation secrets fun t ↦ listAt k t G J

theorem list_point (hm : 0 < m) (hj : quota k * m ≤ (J s).card) :
    listAt k s G J ≤ baseline k (G s) s + centerPool k (G s) s / ((quota k:ℝ)*m) := by
  have hp : 0 < (quota k:ℝ) * m := by exact_mod_cast Nat.mul_pos (quota_pos k) hm
  have hh : (quota k:ℝ) * m ≤ ((J s).card : ℝ) := by exact_mod_cast hj
  have hv := hp.trans_le hh
  have hc : (∑ T ∈ J s, centralAt k (G s T) s) ≤ centerPool k (G s) s := by
    unfold centerPool
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ central_pos k _ _)
  have h := Finset.sum_le_sum (s := J s) (fun T _ ↦ central_upper k (G s) s T)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  refine le_trans (div_le_div_of_nonneg_right (h.trans (add_le_add le_rfl hc)) hv.le) ?_
  rw [add_div,mul_div_cancel_left₀ _ hv.ne']
  exact add_le_add le_rfl (div_le_div_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ central_pos k _ _) hp hh)

theorem list_choice_bound (hm : 0 < m) (hj : ∀ t, quota k * m ≤ (J t).card)
    (hg : listBound k m G) :
    listRate k G J ≤ |linearRate k (listChoice k G) - packedRate k (listChoice k G)| +
      expectation secrets (tailAt k) + (1/2:ℝ)^k := by
  refine (Span.mono_E secrets (fun t ↦ list_point k t m G J hm (hj t))).trans ?_
  unfold baseline
  rw [expectation_add,expectation_add]
  refine add_le_add (add_le_add ?_ le_rfl) ?_
  · rw [linear_average,packed_average]
    unfold listChoice differenceAt expectation
    simp only [mul_sub,Finset.sum_sub_distrib]
    exact le_abs_self _
  have he : (expectation secrets fun t ↦ centerPool k (G t) t / ((quota k:ℝ)*m)) =
      (expectation secrets fun t ↦ centerPool k (G t) t) / ((quota k:ℝ)*m) := by
    unfold expectation
    simp only [← mul_div_assoc,Finset.sum_div]
  rw [he]
  refine (div_le_div_of_nonneg_right (list_pool k m G hg) (by positivity)).trans ?_
  have hp : 0 < (bandCard k:ℝ) := by unfold bandCard; positivity
  have hx : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [quota,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem list_secure (hl : Hard size) (B : Polynomial ℕ)
    (F : ∀ j, Secret j → Response j)
    (hf : ∀ j t u, Fits j (F j t u) (B.eval j))
    (L : ℕ → ℕ) (Y : ∀ j, Secret j → Finset (Secret j))
    (hy : ∀ᶠ j in Filter.atTop, 0 < L j ∧ (∀ t, quota j * L j ≤ (Y j t).card) ∧
      listBound j (L j) (F j)) :
    negligible (fun j ↦ ENNReal.ofReal (listRate j (F j) (Y j))) := by
  have ht := linear_transfer hl B (fun j ↦ listChoice j (F j))
    (fun j t ↦ hf j t (worstIndex j (F j t) t))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add ht tail_small) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hy] with j hj
  exact ENNReal.ofReal_le_ofReal (list_choice_bound j (L j) (F j) (Y j) hj.1 hj.2.1 hj.2.2)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
