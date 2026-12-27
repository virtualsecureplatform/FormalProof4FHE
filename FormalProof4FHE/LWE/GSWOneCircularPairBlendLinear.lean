import FormalProof4FHE.LWE.GSWOneCircularPairRankSecurity

/-! # Signed combinations of projected tests -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairBlend
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open PlantedMasks (delta)

open PairTranslation (Legal advantageAt)
open PairRank (table)

/-! ## Averaging real tests before the projection comparison -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Fin (dimension k) → HelperEntropy.Image k
local notation "idx" => atRoot k

local notation "Tests" => Bits (dimension k) → HelperEntropy.Observation k → ℝ

variable {U : Type} [Fintype U]

noncomputable def blend (w : U → ℝ) (F : U → Tests) (s : Ks) (X : Obs) :=
  ∑ u, w u * F u s X

theorem table_blend (hk : idx ≤ k) (t : Ks) (w : U → ℝ) (F : U → Tests)
    (s : Ks) (C : Rows) :
    table k hk t (blend k w F) s C = ∑ u, w u * table k hk t (F u) s C := by
  unfold PairRank.table expectation blend
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem linear (hk : idx ≤ k) (t : Ks) (w : U → ℝ) (F : U → Tests) (s : Ks) :
    PairRank.change k hk t (blend k w F) s =
      ∑ u, w u * PairRank.change k hk t (F u) s := by
  simp only [PairRank.change,delta,table_blend,Finset.expect_sum_comm,← Finset.mul_expect,
    mul_sub,Finset.sum_sub_distrib]

theorem unit (w : U → ℝ) (F : U → Tests) (hw : (∑ u, |w u|) ≤ 1)
    (hf : ∀ u s X, |F u s X| ≤ 1) (s : Ks) (X : Obs) : |blend k w F s X| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hw)
  exact Finset.sum_le_sum fun u _ ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf u s X)

end

/-! ## A uniform comparison for signed mixtures -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)

local notation "Gaps" => Bits (dimension k) → Bits (dimension k) → ℝ

variable {U : Type} [Fintype U]

noncomputable def total (w : U → ℝ) (G : U → Gaps) (s t : Ks) := ∑ u, w u * G u s t

noncomputable def size (g : Gaps) := 𝔼 s, 𝔼 t, |g s t|

theorem distance {ε : ℝ} (w : U → ℝ) (G H : U → Gaps) (hw : ∑ u, |w u| = 1)
    (he : ∀ u, size k (fun s t ↦ G u s t - H u s t) ≤ ε) :
    size k (fun s t ↦ total k w G s t - total k w H s t) ≤ ε := by
  let F := fun u s t ↦ G u s t - H u s t
  have hh (s t : Ks) :
      |total k w G s t - total k w H s t| ≤ ∑ u, |w u| * |F u s t| := by
    simp only [total,← Finset.sum_sub_distrib,← mul_sub]
    simpa only [F,abs_mul] using Finset.abs_sum_le_sum_abs
      (fun u ↦ w u * F u s t) Finset.univ
  refine (Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun t _ ↦
    hh s t).trans ?_
  simp only [Finset.expect_sum_comm,← Finset.mul_expect]
  refine le_trans (b := ∑ u, |w u| * ε) (Finset.sum_le_sum fun u _ ↦
    mul_le_mul_of_nonneg_left (he u) (abs_nonneg _)) ?_
  rw [← Finset.sum_mul,hw,one_mul]

theorem triangle (g f : Gaps) :
    size k g ≤ size k (fun s t ↦ g s t - f s t) + size k f := by
  unfold size
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun t _ ↦ by
    simpa only [sub_zero] using abs_sub_le (g s t) (f s t) 0

end

end FormalProof4FHE.LWE.GSWOneCircular.PairBlend
