import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstGraphPivots

/-! # Negligible mass of affine matches under a hard prior -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open scoped Classical

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction

variable (k : ℕ)

variable {r : ℕ → ℕ} (e : LayoutAt r k)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

def priorHardAt (P : Polynomial ℕ) (E : ∀ j, LayoutAt r j)
    (μ : ∀ j, ProbComp (Bits (r j))) :=
  ∀ D : ∀ j, Decoder r j, (∀ j, innerFits j (D j) (P.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (expectation (μ j) (innerScore j (E j) (D j))))

noncomputable def mass (μ : ProbComp (Bits (r k))) (S : Finset (Bits (r k))) :=
  ∑ s ∈ S, Pr[= s | μ].toReal

theorem constant_score (t s : Bits (r k)) :
    innerScore k e (fun _ ↦ t) s = if s = t then (1:ℝ) else 0 := by
  rw [innerScore,← RandomCheck.indicator,expectation_map,expectation_const]
  simp [eq_comm]

variable {P : Polynomial ℕ} {E : ∀ j, LayoutAt r j} {μ : ∀ j, ProbComp (Bits (r j))}

theorem point_small (h : priorHardAt P E μ) (t : ∀ j, Bits (r j)) :
    negligible (fun j ↦ ENNReal.ofReal (Pr[= t j | μ j].toReal)) := by
  have hh := h (fun j _ ↦ t j) (fun j _ ↦ (Builds.constant _ _).budget (Nat.zero_le _))
  simp_rw [show ∀ j, innerScore j (E j) (fun _ ↦ t j) =
    fun s ↦ if s = t j then (1:ℝ) else 0 from fun j ↦ funext (constant_score j (E j) (t j)),
    RandomCheck.indicator] at hh
  exact hh

theorem small_mass (h : priorHardAt P E μ) (Q : Polynomial ℕ)
    (S : ∀ j, Finset (Bits (r j))) (hs : ∀ j, (S j).card ≤ Q.eval j) :
    negligible (fun j ↦ ENNReal.ofReal (mass (r := r) j (μ j) (S j))) := by
  choose t _ ht using fun j ↦ Finset.exists_max_image Finset.univ
    (fun x ↦ Pr[= x | μ j].toReal) Finset.univ_nonempty
  refine negligible_of_le ?_ (scaled Q (point_small h t))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold mass
  refine (Finset.sum_le_sum (fun s (_ : s ∈ S j) ↦ ht j s (Finset.mem_univ _))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs j) ENNReal.toReal_nonneg

theorem affine_mass (h : priorHardAt P E μ) (Q : Polynomial ℕ)
    (t : ∀ j, Fin (Q.eval j) → HalfAt r j) :
    negligible (fun j ↦ ENNReal.ofReal (mass (r := r) j (μ j) (covered j (E j) (t j)))) := by
  apply small_mass h (Q*(Clique.Direct.Flip.Original.size+1))
  intro j
  rw [Polynomial.eval_mul,Polynomial.eval_add,size_eq,Polynomial.eval_one]
  have hn := Fintype.card_congr (E j)
  simp only [Fintype.card_sum,Fintype.card_fin] at hn
  exact (covered_bound j _ _).trans (Nat.mul_le_mul_left _ (by omega))

theorem graph_mass (h : priorHardAt P E μ) (Q : Polynomial ℕ) (m : ℕ → ℕ)
    (H : ∀ j, Fin (m j) → Fin (r j) → Fin (r j) → Prop)
    (t : ∀ j, Fin (m j) → HalfAt r j)
    (hs : ∀ j, (∑ i, (freeSets (H j i)).card) ≤ Q.eval j) :
    negligible (fun j ↦ ENNReal.ofReal
      (mass (r := r) j (μ j) (graphMenu j (E j) (H j) (t j)))) :=
  small_mass h Q _ (fun j ↦ (graphMenu_bound j _ _ _).trans (hs j))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
