import FormalProof4FHE.LWE.GSWOneCircularWordSwapRelease
import FormalProof4FHE.LWE.GSWOneCircularEntrySwapExchange

/-! # A uniform hidden transposition controls arbitrary permutations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenSwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativePublic (run)
open NativeParity (accept)
open EntrySwap (applyMap apply_save)
open FormalProof4FHE.BlockBinary

section

open Equiv
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "L" => Fintype.card I

noncomputable def gradient (F : Perm I → ℝ) (σ : Perm I) : ℝ :=
  F σ - 𝔼 p : I × I, F (swap p.1 p.2 * σ)

noncomputable def edge (F : Perm I → ℝ) (a b : I) (σ : Perm I) : ℝ :=
  F σ - F (swap a b * σ)

theorem conjugate (F : Perm I → ℝ) (τ σ : Perm I) :
    ∑ p : I × I, F (τ * (swap p.1 p.2 * σ)) =
    ∑ p : I × I, F (swap p.1 p.2 * (τ * σ)) := by
  simpa only [Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,← mul_assoc,mul_swap_eq_swap_mul τ] using
    (Equiv.prodCongr τ τ).sum_comp (fun p ↦ F (swap p.1 p.2 * (τ * σ)))

theorem edge_equation (F : Perm I → ℝ) (a b : I) (σ : Perm I) :
    ∑ p : I × I, (edge F a b σ - edge F a b (swap p.1 p.2 * σ)) =
      (L:ℝ)^2 * (gradient F σ - gradient F (swap a b * σ)) := by
  let : Nonempty I := ⟨a⟩
  have hn : (L:ℝ) ≠ 0 := by positivity
  simp only [edge,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,nsmul_eq_mul,gradient,Fintype.expect_eq_sum_div_card,
    Nat.cast_mul,conjugate F (swap a b) σ]
  field_simp
  ring

theorem edge_upper (F : Perm I → ℝ) {ε : ℝ} (h : ∀ σ, |gradient F σ| ≤ ε)
    (a b : I) (σ : Perm I) : edge F a b σ ≤ (L:ℝ)^2 * ε := by
  obtain ⟨τ,_,ht⟩ := Finset.exists_max_image Finset.univ (edge F a b) Finset.univ_nonempty
  refine (ht σ (Finset.mem_univ _)).trans ?_
  have hl := Finset.single_le_sum (s := Finset.univ)
    (f := fun p : I × I ↦ edge F a b τ - edge F a b (swap p.1 p.2 * τ))
    (fun _ _ ↦ sub_nonneg.mpr (ht _ (Finset.mem_univ _))) (Finset.mem_univ (a,b))
  have hs : edge F a b (swap a b * τ) = -edge F a b τ := by
    rw [edge,← mul_assoc,swap_mul_self,one_mul,edge,neg_sub]
  change edge F a b τ - edge F a b (swap a b * τ) ≤ _ at hl
  rw [hs,edge_equation] at hl
  have hu := sub_le_sub (abs_le.mp (h τ)).2 (abs_le.mp (h (swap a b * τ))).1
  linarith only [hl,mul_le_mul_of_nonneg_left hu (sq_nonneg (L:ℝ))]

theorem edge_bound (F : Perm I → ℝ) {ε : ℝ} (h : ∀ σ, |gradient F σ| ≤ ε)
    (a b : I) (σ : Perm I) : |F (swap a b * σ) - F σ| ≤ (L:ℝ)^2 * ε := by
  have hu := edge_upper F h a b (swap a b * σ)
  rw [edge,← mul_assoc,swap_mul_self,one_mul] at hu
  exact abs_sub_le_iff.mpr ⟨hu,edge_upper F h a b σ⟩

theorem path_bound (F : Perm I → ℝ) {ε : ℝ} (h : ∀ σ, |gradient F σ| ≤ ε)
    (σ : Perm I) :
    |F 1 - F σ| ≤ (σ.support.card:ℝ) * ((L:ℝ)^2 * ε) := by
  by_cases he : ∀ a, σ a = a
  · have : σ = 1 := Equiv.ext he
    simp [this]
  obtain ⟨a,ha⟩ := not_forall.mp he
  have ht := Perm.card_support_swap_mul ha
  have hs : ((swap a (σ a) * σ).support.card:ℝ) + 1 ≤ σ.support.card := by
    exact_mod_cast ht
  have hn := (abs_nonneg _).trans (h 1)
  refine (abs_sub_le _ (F (swap a (σ a) * σ)) _).trans ?_
  refine (add_le_add (path_bound F h _) (edge_bound F h a (σ a) σ)).trans ?_
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right hs (by positivity)
termination_by σ.support.card

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenSwap
