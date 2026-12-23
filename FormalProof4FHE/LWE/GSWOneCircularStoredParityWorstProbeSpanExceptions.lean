import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanAuxSecure

/-! # Counting triples outside a common output span -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {n m r t : ℕ}
local notation "B" i:arg => Prediction.Bits i

variable (F : B n → B n) {s : ℕ} (A : Fin s → B n)

noncomputable def exceptions := Finset.univ.filter fun U : Finset (Fin n) ↦
  U.card = 3 ∧ ∃ i j l x, U = {i,j,l} ∧
    ¬ ∃ c, ∀ o ∉ U, encode A c o = variation F i j l x o

def avoids (J : Finset (Fin n)) := ∀ U ∈ exceptions F A, ¬ U ⊆ J

def few (r : ℕ) := 2 * ((exceptions F A).card * (n-3).choose (r-3)) ≤ n.choose r

theorem many_avoid (r : ℕ) (hs : few F A r) :
    (blocks n r).card ≤ 2 * ((blocks n r).filter (avoids F A)).card := by
  let Z := fun U : Finset (Fin n) ↦ (blocks n r).filter (U ⊆ ·)
  have hb : (blocks n r).filter (fun J ↦ ¬avoids F A J) ⊆ (exceptions F A).biUnion Z := by
    intro A hA
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hA
    unfold avoids at hc
    push Not at hc
    obtain ⟨U,hU,hu⟩ := hc
    exact Finset.mem_biUnion.mpr ⟨U,hU,Finset.mem_filter.mpr ⟨ha,hu⟩⟩
  have hc := (Finset.card_le_card hb).trans Finset.card_biUnion_le
  have ht := hc.trans (Finset.sum_le_sum (fun U hU ↦ containing r U
    (Finset.mem_filter.mp hU).2.1))
  rw [Finset.sum_const,smul_eq_mul] at ht
  have hh := Finset.card_filter_add_card_filter_not (s := blocks n r) (avoids F A)
  rw [block_count] at hh ⊢
  unfold few at hs
  omega


theorem outside_span (J : Finset (Fin n)) (h : avoids F A J)
    (i j l : Fin n) (x : B n) (hu : ({i,j,l} : Finset (Fin n)) ⊆ J) :
    ∃ c, ∀ o ∉ ({i,j,l} : Finset (Fin n)), encode A c o = variation F i j l x o := by
  by_contra hn
  have hc : ({i,j,l} : Finset (Fin n)).card = 3 := by
    by_contra hd
    apply hn
    refine ⟨origin s,fun o _ ↦ ?_⟩
    have hz : encode A (origin s) o = false := by
      change form (origin s) (fun i ↦ A i o) = false
      rw [form_comm,form_zero]
    rw [hz]
    exact (Bool.eq_false_iff.mpr fun ht ↦ hd (distinct (fun z ↦ F z o) i j l x ht)).symm
  exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,i,j,l,x,rfl,hn⟩) hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
