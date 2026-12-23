import FormalProof4FHE.LWE.GSWOneCircularReorderWindow

/-! # Averaging the retained interactions over blocks of prescribed size -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n m : ℕ}

noncomputable def kernelAt (u j : ℕ) :=
  if reach u < j then -forecast u (fun x ↦ x^j) else 0

noncomputable def inBlock (u : ℕ) (f : Groups n → ℝ) (T : Groups n) :=
  ∑ U ∈ T.powerset, Interaction.coeff f U * kernelAt u U.card

theorem on_image (u : ℕ) (f : Groups n → ℝ) (e : Fin m ↪ Fin n) :
    inBlock u f (Finset.univ.map e) = remainder u (fun S ↦ f (S.map e)) := by
  have he : (Finset.univ : Finset (Groups m)).map (Finset.mapEmbedding e).toEmbedding =
      (Finset.univ.map e).powerset := by
    apply Finset.eq_of_subset_of_card_le
    · intro A hA
      obtain ⟨B,_,rfl⟩ := Finset.mem_map.mp hA
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ B))
    · simp [Groups,Fintype.card_finset]
  rw [inBlock,← he,Finset.sum_map,remainder,Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  change Interaction.coeff f (U.map e) * kernelAt u (U.map e).card = _
  rw [Finset.card_map,kernelAt,restrict_coeff]
  by_cases hu : reach u < U.card
  · have hz : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
      (Finset.card_pos.mp ((Nat.zero_le _).trans_lt hu))
    have hb : blend (monomialAt U) = fun x ↦ x^U.card := funext (monomial_blend U)
    simp [hu,discrepancyAt,hb,monomialAt,hz]
  · simp [hu]

noncomputable def share (n m j : ℕ) := (m.choose j : ℝ) / n.choose j

noncomputable def pooled (u m : ℕ) (f : Groups n → ℝ) :=
  ∑ j ∈ Finset.range (n+1), Color.total f j * kernelAt u j * share n m j

theorem pool_eq (u : ℕ) (f : Groups n → ℝ) (hm : m ≤ n) :
    mean (inBlock u f) m = pooled u m f := by
  have he (T : Groups n) : inBlock u f T =
      ∑ U, Interaction.coeff f U * kernelAt u U.card * monomialAt U T := by
    have h : Finset.univ.filter (fun U ↦ U ⊆ T) = T.powerset := by ext; simp
    simp only [monomialAt,mul_ite,mul_one,mul_zero,← Finset.sum_filter,h,inBlock]
  have hr : ∀ U ∈ (Finset.univ : Finset (Groups n)), U.card ∈ Finset.range (n+1) :=
    fun U _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ U))
  calc
    _ = ∑ U, Interaction.coeff f U * kernelAt u U.card * mean (monomialAt U) m := by
      unfold mean
      simp_rw [he]
      rw [Finset.sum_comm,Finset.sum_div]
      simp only [← Finset.mul_sum,mul_div_assoc]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hr,pooled]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Color.total,Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      rw [monomial_mean _ m hm,(Finset.mem_filter.mp hU).2,share]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
