import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixConditional

/-! # A bound for many alternative responses on genuine fresh draws -/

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

noncomputable def differenceAt (t : Secret k) := linearAt k (G t) s - packedAt k (G t) s

noncomputable def worstIndex :=
  (Finset.exists_max_image Finset.univ (differenceAt k G s) Finset.univ_nonempty).choose

theorem index_max (t : Secret k) :
    differenceAt k G s t ≤ differenceAt k G s (worstIndex k G s) :=
  (Finset.exists_max_image Finset.univ (differenceAt k G s)
    Finset.univ_nonempty).choose_spec.2 t (Finset.mem_univ _)

noncomputable def selected : Response k := fun t ↦ G (worstIndex k G t)

theorem spread_bound :
    (expectation secrets fun t ↦ differenceAt k G t (worstIndex k G t)) ≤
      |linearRate k (selected k G) - packedRate k (selected k G)| := by
  rw [linear_average,packed_average]
  unfold differenceAt selected expectation
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact le_abs_self _

noncomputable def pool := ∑ u : Secret k, packedAt k (G u) s

theorem pool_bound :
    (expectation secrets (pool k G)) ≤ (2:ℝ)^(charge k) := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,div_le_iff₀ (by positivity)]
  unfold pool
  rw [Finset.sum_comm]
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Secret k)))
    (fun u _ ↦ packed_total k (G u))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using he

def abundant (a : ℝ) : Prop :=
  2^(charge k + k) ≤ (Finset.univ.filter fun u ↦ a ≤ linearAt k (G u) s).card

theorem abundance_point (a : ℝ) (h : abundant k G s a) :
    a ≤ differenceAt k G s (worstIndex k G s) + pool k G s / (2:ℝ)^(charge k + k) := by
  let T := Finset.univ.filter fun u ↦ a ≤ linearAt k (G u) s
  let b := a - differenceAt k G s (worstIndex k G s)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have hp : 0 ≤ pool k G s := Finset.sum_nonneg fun _ _ ↦ packed_pos k _ _
  by_cases hb : 0 ≤ b
  · have hc : (2:ℝ)^(charge k + k) ≤ T.card := by
      have hh : 2^(charge k + k) ≤ T.card := h
      exact_mod_cast hh
    refine (mul_le_mul_of_nonneg_left hc hb).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
    unfold pool
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ T) (fun _ _ _ ↦ packed_pos k _ _))
    intro u hu
    have ha := (Finset.mem_filter.mp hu).2
    have hm := index_max k G s u
    unfold b
    unfold differenceAt at hm ⊢
    linarith
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) (by positivity)).trans hp


theorem abundance_bound (a : Secret k → ℝ) (h : ∀ t, abundant k G t (a t)) :
    expectation secrets a ≤ |linearRate k (selected k G) - packedRate k (selected k G)| +
      (1/2:ℝ)^k := by
  refine (Span.mono_E secrets (fun t ↦ abundance_point k G t (a t) (h t))).trans ?_
  rw [expectation_add]
  refine add_le_add (spread_bound k G) ?_
  have he : (expectation secrets fun t ↦ pool k G t / (2:ℝ)^(charge k + k)) =
      expectation secrets (pool k G) / (2:ℝ)^(charge k + k) := by
    unfold expectation
    simp only [← mul_div_assoc,Finset.sum_div]
  rw [he]
  refine (div_le_div_of_nonneg_right (pool_bound k G) (by positivity)).trans ?_
  rw [pow_add,div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem abundance_secure (hl : Hard size) (B : Polynomial ℕ) (F : ∀ j, Response j)
    (hf : ∀ j t, Fits j (F j t) (B.eval j)) (a : ∀ j, Secret j → ℝ)
    (h : ∀ᶠ j in Filter.atTop, ∀ t, abundant j (F j) t (a j t)) :
    negligible (fun j ↦ ENNReal.ofReal (expectation ($ᵗ Secret j) (a j))) := by
  have ht := linear_transfer hl B (fun j ↦ selected j (F j))
    (fun j t ↦ hf j (worstIndex j (F j) t))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h] with j hj
  exact ENNReal.ofReal_le_ofReal (abundance_bound j (F j) (a j) hj)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
