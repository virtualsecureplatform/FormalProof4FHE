import FormalProof4FHE.LWE.GSWOneCircularDiscTangentStable

/-! # Circuits for enlarging a stable vertex record -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TrimRecord
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open Tangent.Clique.Direct.Reorder.Block
open NativeAdaptive (count_gate counter)
open FormalProof4FHE.BlockBinary

/-! ## Reserving the first few unreported vertices -/

section
variable {n : ℕ}
local notation "Rows" => Finset (Fin n)

def earlier (U : Rows) (i : Fin n) := U.filter (· < i)

def reserve (U : Rows) (a : ℕ) := U.filter (fun i ↦ (earlier U i).card < a)

def report (V : Rows) (a : ℕ) := (reserve Vᶜ a)ᶜ

theorem upper (U : Rows) (a : ℕ) : (reserve U a).card ≤ a := by
  let S := reserve U a
  by_cases h : S.Nonempty
  · let i := S.max' h
    have hi : (earlier U i).card < a := (Finset.mem_filter.mp (S.max'_mem h)).2
    have hs : S ⊆ insert i (earlier U i) := by
      intro j hj
      rcases (S.le_max' j hj).eq_or_lt with h'|h'
      · exact Finset.mem_insert.mpr (Or.inl h')
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,h'⟩)
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans hi)
  change S.card ≤ _
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem count_reserve (U : Rows) (a : ℕ) : (reserve U a).card = min U.card a := by
  let S := reserve U a
  have hs : S ⊆ U := Finset.filter_subset _ _
  refine le_antisymm (le_min (Finset.card_le_card hs) (upper U a)) ?_
  by_cases h : (U \ S).Nonempty
  · let i := (U \ S).min' h
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp ((U \ S).min'_mem h)
    have hh : a ≤ (earlier U i).card :=
      le_of_not_gt fun h' ↦ hn (Finset.mem_filter.mpr ⟨hi,h'⟩)
    have he : earlier U i ⊆ S := by
      intro j hj
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      by_contra hh
      exact hj'.not_ge ((U \ S).min'_le j (Finset.mem_sdiff.mpr ⟨hj,hh⟩))
    exact (min_le_right _ _).trans (hh.trans (Finset.card_le_card he))
  have hu : U ⊆ S := fun j hj ↦ by
    by_contra hh
    exact h ⟨j,Finset.mem_sdiff.mpr ⟨hj,hh⟩⟩
  exact (min_le_left _ _).trans (Finset.card_le_card hu)

theorem subset (V : Rows) (a : ℕ) : V ⊆ report V a := by
  intro i hi
  exact Finset.mem_compl.mpr fun h ↦
    Finset.mem_compl.mp (Finset.mem_filter.mp h).1 hi

theorem complement (V : Rows) (a : ℕ) : n - (report V a).card = min (n-V.card) a := by
  simpa only [Finset.card_compl,Fintype.card_fin] using
    (show (report V a)ᶜ.card = min Vᶜ.card a by rw [report,compl_compl,count_reserve])

theorem membership (V : Rows) (a : ℕ) (i : Fin n) :
    i ∈ report V a ↔ i ∈ V ∨ a ≤ (earlier Vᶜ i).card := by
  simp [report,reserve,imp_iff_not_or]

end

/-! ## Deterministic gates for the additional membership tests -/

section
variable {X Y : Type} {S : Signals X} {b : ℕ}

theorem coin (send : Y → X) (g : Y → Bool) {F : X → ProbComp Bool}
    (hf : Mixture S F b)
    (hg : ∀ y, Sketch.accept (F (send y)) = if g y then 1 else 0) :
    ∃ f : X → Bool, Builds S {f} b ∧ ∀ y, f (send y) = g y := by
  obtain ⟨J,hJ,p,f,hp,ht,hb,he⟩ := hf
  obtain ⟨i,hi,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ht ▸ one_ne_zero :
    (∑ i, p i) ≠ 0)
  have hpi := lt_of_le_of_ne (hp i) (Ne.symm hne)
  refine ⟨f i,hb i,?_⟩
  intro y
  have h := (he (send y)).symm.trans (hg y)
  let v := fun j ↦ p j * Sketch.accept (pure (f j (send y)))
  have hv (j) : 0 ≤ v j ∧ v j ≤ p j := by
    unfold v
    cases hj : f j (send y) <;> simp [Sketch.accept,hp]
  have hv' : (∑ j, v j) = if g y then 1 else 0 := h
  cases hy : g y
  · by_contra hn
    have hi' : f i (send y) = true := Bool.eq_true_of_not_eq_false hn
    have hh := (Finset.single_le_sum (f := v) (fun j _ ↦ (hv j).1) hi).trans_eq hv'
    simp [v,hi',hy,Sketch.accept] at hh
    exact hpi.not_ge hh
  by_contra hn
  have hi' : f i (send y) = false := Bool.eq_false_iff.mpr hn
  have hh := Finset.single_le_sum (f := fun j ↦ p j - v j)
    (fun j _ ↦ sub_nonneg.mpr (hv j).2) hi
  rw [Finset.sum_sub_distrib,ht,hv'] at hh
  simp [v,hi',hy,Sketch.accept] at hh
  exact hpi.not_ge hh

variable {n : ℕ}

def gates (n b : ℕ) := b + counter n (b+0+1) + 1

theorem membership_gate (V : X → Finset (Fin n))
    (hv : ∀ i, Builds S {fun x ↦ decide (i ∈ V x)} b) (a : ℕ) (i : Fin n) :
    Builds S {fun x ↦ decide (i ∈ report (V x) a)} (gates n b) := by
  let T := fun x ↦ earlier (V x)ᶜ i
  have he (j : Fin n) : Builds S {fun x ↦ decide (j ∈ T x)} (b+0+1) := by
    convert combine (hv j) (.constant _ (decide (j < i))) (fun u v ↦ (!u) && v) using 1
    congr 1
    funext x
    simp [T,earlier]
  unfold gates
  convert combine (hv i) (count_gate T he a) (fun u v ↦ u || v) using 1
  congr 1
  funext x
  simp [membership,T]

end

end FormalProof4FHE.LWE.GSWOneCircular.TrimRecord
