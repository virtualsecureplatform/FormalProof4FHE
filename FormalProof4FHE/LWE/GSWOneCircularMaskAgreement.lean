import FormalProof4FHE.LWE.GSWOneCircularMaskGuessSharp

/-! # Counting exact agreement of affine forms with binary pair products -/

open OracleComp Matrix
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Agreement
open Prediction GSWSelfKey

variable {q d : ℕ} [NeZero q] (S : Finset (Bits d))

def basis (i : Option (Fin d)) : S → ZMod q :=
  fun x ↦ i.elim 1 (binaryEmbed x.val)

def forms (q : ℕ) [NeZero q] := Submodule.span (ZMod q) (Set.range (basis (q := q) S))

theorem basic (i : Option (Fin d)) : basis S i ∈ forms S q :=
  Submodule.subset_span (Set.mem_range_self _)

theorem unit : (1 : S → ZMod q) ∈ forms S q := basic S none

omit [NeZero q] in
theorem square (i : Fin d) :
    basis S (q := q) (some i) * basis S (some i) = basis S (some i) := by
  ext x
  cases h : x.val i <;> simp [basis, binaryEmbed, h]

def complete (q : ℕ) [NeZero q] := ∀ i j : Fin d, i ≠ j →
  basis S (some i) * basis S (some j) ∈ forms S q

theorem closed (hc : complete S q) (f h : S → ZMod q) (hf : f ∈ forms S q)
    (hh : h ∈ forms S q) : f * h ∈ forms S q := by
  have step (i : Option (Fin d)) : basis S i * h ∈ forms S q := by
    unfold forms at hh
    obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod q)).mp hh
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [mul_smul_comm]
    apply Submodule.smul_mem
    cases i with
    | none => change 1 * basis S j ∈ forms S q; rw [one_mul]; exact basic S j
    | some i =>
      cases j with
      | none => change basis S (some i) * 1 ∈ forms S q; rw [mul_one]; exact basic S _
      | some j =>
        by_cases he : i = j
        · subst j; rw [square]; exact basic S _
        exact hc i j he
  unfold forms at hf
  obtain ⟨b,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod q)).mp hf
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (step i)

theorem point (hc : complete S q) (x : S) :
    (fun y : S ↦ if x = y then (1 : ZMod q) else 0) ∈ forms S q := by
  let f (i : Fin d) : S → ZMod q :=
    if x.val i then basis S (some i) else 1 - basis S (some i)
  have hf (i : Fin d) : f i ∈ forms S q := by
    unfold f
    split
    · exact basic S _
    exact Submodule.sub_mem _ (unit S) (basic S _)
  have hp (I : Finset (Fin d)) : (∏ i ∈ I, f i) ∈ forms S q := by
    induction I using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact unit S
    | @insert i I hi ih => rw [Finset.prod_insert hi]; exact closed S hc _ _ (hf i) ih
  convert hp Finset.univ using 1
  funext y
  rw [Finset.prod_apply]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases h : x.val i <;> simp [f, h, basis, binaryEmbed]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun h ↦ he (Subtype.ext h))
  symm
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases ha : x.val i <;> cases hb : y.val i <;> simp_all [f, basis, binaryEmbed]

theorem limit (hq : 1 < q) (hc : complete S q) : S.card ≤ d + 1 := by
  let L (b : Option (Fin d) → ZMod q) := ∑ i, b i • basis (q := q) S i
  have hs : Function.Surjective L := by
    intro h
    have hh : h ∈ forms S q := by
      have he : h = ∑ x : S, h x • (fun y : S ↦ if x = y then (1 : ZMod q) else 0) := by
        funext y
        simp [Finset.sum_apply]
      rw [he]
      exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (point S hc x)
    exact (Submodule.mem_span_range_iff_exists_fun (ZMod q)).mp hh
  have h := Fintype.card_le_of_surjective L hs
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_option, Fintype.card_fin,
    Fintype.card_coe] at h
  exact (pow_le_pow_iff_right₀ hq).mp h

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Agreement
