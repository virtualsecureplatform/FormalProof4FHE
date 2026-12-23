import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstShrinkSecurity

/-! # Cardinality of a set on which every binary product is affine -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open scoped Classical

section Products

variable {n q : ℕ} (S : Finset (Bits n))
local notation "R" => ZMod q

def coord (i : Fin n) (x : ↥S) : R := binaryEmbed x.val i

def form (c : R × (Fin n → R)) (x : ↥S) :=
  c.1 + ∑ i, c.2 i * coord S i x

def represent (f : ↥S → R) := ∃ c, form S c = f

theorem const_form (a : R) : represent S (fun _ ↦ a) := by
  refine ⟨(a,0),?_⟩
  funext x
  simp [form]

theorem proj_form (i : Fin n) : represent S (coord (q := q) S i) := by
  refine ⟨(0,fun j ↦ if j = i then 1 else 0),?_⟩
  funext x
  simp [form,ite_mul]

theorem add_form {f g : ↥S → R} (hf : represent S f) (hg : represent S g) :
    represent S (fun x ↦ f x + g x) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  refine ⟨a+b,?_⟩
  funext x
  simp only [form,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  abel

theorem scale_form (a : R) {f : ↥S → R} (hf : represent S f) :
    represent S (fun x ↦ a * f x) := by
  obtain ⟨b,rfl⟩ := hf
  refine ⟨(a*b.1,fun i ↦ a*b.2 i),?_⟩
  funext x
  simp [form,mul_add,Finset.mul_sum,mul_assoc]

theorem sum_form {I : Type} (t : Finset I) (f : I → ↥S → R)
    (hf : ∀ i, represent S (f i)) : represent S (fun x ↦ ∑ i ∈ t, f i x) := by
  induction t using Finset.induction_on with
  | empty => simpa using const_form S (0:R)
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_form S (hf i) ih

def linearProducts (q : ℕ) :=
  ∀ i j : Fin n, i ≠ j → represent S (fun x ↦ coord (q := q) S i x * coord S j x)

theorem times_bit (h : linearProducts S q) (i : Fin n) {f : ↥S → R} (hf : represent S f) :
    represent S (fun x ↦ f x * coord S i x) := by
  obtain ⟨c,rfl⟩ := hf
  simp only [form,add_mul,Finset.sum_mul,mul_assoc]
  refine add_form S (scale_form S c.1 (proj_form S i)) ?_
  apply sum_form
  intro j
  apply scale_form
  by_cases he : j = i
  · subst j
    have hid (x : ↥S) : coord (q := q) S i x * coord S i x = coord S i x := by
      cases hh : x.val i <;> simp [coord,binaryEmbed,hh]
    simp_rw [hid]
    exact proj_form S i
  exact h j i he

theorem delta_form (h : linearProducts S q) (y : ↥S) :
    represent S (fun x ↦ if x = y then (1:R) else 0) := by
  have hh (t : Finset (Fin n)) :
      represent S (fun x ↦ if ∀ i ∈ t, x.val i = y.val i then (1:R) else 0) := by
    induction t using Finset.induction_on with
    | empty => simpa using const_form S (1:R)
    | @insert i t hi ih =>
      have hm := times_bit S h i ih
      cases hb : y.val i
      · have hs := add_form S ih (scale_form S (-1) hm)
        convert hs using 1
        funext x
        cases hx : x.val i <;> simp [coord,binaryEmbed,hb,hx]
        split <;> simp
      · convert hm using 1
        funext x
        cases hx : x.val i <;> simp [coord,binaryEmbed,hb,hx]
  simpa only [Finset.mem_univ,forall_const,← funext_iff,Subtype.val_inj] using hh Finset.univ

theorem card_bound [NeZero q] (hq : 1 < q) (h : linearProducts S q) : S.card ≤ n+1 := by
  have hs : Function.Surjective (form (q := q) S) := by
    intro f
    have ht := sum_form S Finset.univ (fun y x ↦ f y * (if x = y then 1 else 0))
      (fun y ↦ scale_form S (f y) (delta_form S h y))
    simpa [represent,mul_ite] using ht
  have hc := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,ZMod.card] at hc
  rw [mul_comm,← pow_succ] at hc
  exact (Nat.pow_le_pow_iff_right hq).mp hc

end Products

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
