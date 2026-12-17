import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixCentralRate

/-! # One negligible envelope for averages and order statistics -/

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

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active (ones ceiling concentration)
variable (C : Seed k)


noncomputable def centerPool := ∑ u : Secret k, centralAt k (G u) s

theorem center_pool_bound : expectation secrets (centerPool k G) ≤ (bandCard k:ℝ) := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,div_le_iff₀ (by positivity)]
  unfold centerPool
  rw [Finset.sum_comm]
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Secret k)))
    (fun u _ ↦ central_sum k (G u))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using he

def quota := bandCard k * 2^k

theorem quota_pos : 0 < quota k := by unfold quota bandCard; positivity

noncomputable def baseline :=
  differenceAt k G s (worstIndex k G s) + tailAt k s

noncomputable def envelope := baseline k G s + centerPool k G s / (quota k:ℝ)

theorem central_upper (u : Secret k) :
    linearAt k (G u) s ≤ baseline k G s + centralAt k (G u) s := by
  have he := sub_le_iff_le_add.mp (index_max k G s u)
  rw [baseline,add_assoc]
  exact he.trans (add_le_add le_rfl (restrict_center k _ _))

theorem envelope_bound :
    expectation secrets (envelope k G) ≤
      |linearRate k (selected k G) - packedRate k (selected k G)| +
      expectation secrets (tailAt k) + (1/2:ℝ)^k := by
  unfold envelope baseline
  rw [expectation_add,expectation_add]
  refine add_le_add (add_le_add (spread_bound k G) le_rfl) ?_
  have he : (expectation secrets fun t ↦ centerPool k G t / (quota k:ℝ)) =
      expectation secrets (centerPool k G) / (quota k:ℝ) := by
    unfold expectation
    simp only [← mul_div_assoc,Finset.sum_div]
  rw [he]
  refine (div_le_div_of_nonneg_right (center_pool_bound k G) (by positivity)).trans ?_
  have hp : 0 < (bandCard k:ℝ) := by unfold bandCard; positivity
  rw [quota,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem envelope_secure (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Response j)
    (hf : ∀ j t, Fits j (F j t) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (expectation ($ᵗ Secret j) (envelope j (F j)))) := by
  have ht := linear_transfer hl B (fun j ↦ selected j (F j))
    (fun j t ↦ hf j (worstIndex j (F j) t))
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (envelope_bound j (F j)))
    (negligible_ofReal_add (negligible_ofReal_add ht tail_small)
      DiscreteGaussianTail.half_pow_negligible)

theorem quota_upper (a : ℝ)
    (h : quota k ≤ (Finset.univ.filter fun u ↦ a ≤ linearAt k (G u) s).card) :
    a ≤ envelope k G s := by
  let T := Finset.univ.filter fun u ↦ a ≤ linearAt k (G u) s
  let b := a - baseline k G s
  have hp : 0 ≤ centerPool k G s := Finset.sum_nonneg fun _ _ ↦ central_pos k _ _
  have hq : (0:ℝ) < quota k := by exact_mod_cast quota_pos k
  rw [envelope,← sub_le_iff_le_add',le_div_iff₀ hq]
  by_cases hb : 0 ≤ b
  · have hc : (quota k:ℝ) ≤ T.card := Nat.cast_le.mpr h
    refine (mul_le_mul_of_nonneg_left hc hb).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
    unfold centerPool
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ T) (fun _ _ _ ↦ central_pos k _ _))
    intro u hu
    exact sub_le_iff_le_add'.mpr (((Finset.mem_filter.mp hu).2).trans (central_upper k G s u))
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hq.le).trans hp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
