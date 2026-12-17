import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstAffinePivots

/-! # Bounding affine agreement by the number of independent sets -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open scoped Classical

variable {n q : ℕ} (S : Finset (Bits n)) (G : Fin n → Fin n → Prop)
local notation "R" => ZMod q

def freeSet (t : Finset (Fin n)) := ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬G i j

noncomputable def freeSets := Finset.univ.filter (freeSet G)

def mon (t : Finset (Fin n)) (x : ↥S) : R := ∏ i ∈ t, coord S i x

theorem insert_mon (t : Finset (Fin n)) (i : Fin n) (x : ↥S) :
    coord (q := q) S i x * mon S t x = mon S (insert i t) x := by
  unfold mon
  by_cases h : i ∈ t
  · rw [Finset.insert_eq_of_mem h,← Finset.mul_prod_erase _ _ h,← mul_assoc]
    have he : coord (q := q) S i x * coord S i x = coord S i x := by
      cases hh : x.val i <;> simp [coord,binaryEmbed,hh]
    rw [he]
  rw [Finset.prod_insert h]

def moment (w : ↥S → R) (t : Finset (Fin n)) := ∑ x, w x * mon S t x

def onGraph (q : ℕ) := ∀ i j : Fin n, i ≠ j → G i j →
  represent S (fun x ↦ coord (q := q) S i x * coord S j x)

theorem pair_moment (i j : Fin n) (c : R × (Fin n → R))
    (hc : form S c = fun x ↦ coord S i x * coord S j x)
    (w : ↥S → R) (t : Finset (Fin n)) :
    moment S w (insert i (insert j t)) = c.1 * moment S w t +
      ∑ l, c.2 l * moment S w (insert l t) := by
  unfold moment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n)),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← insert_mon,← insert_mon,← mul_assoc (coord S i x),← congrFun hc x]
  simp only [form,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,← insert_mon]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem moments_all (hg : onGraph S G q) (u v : ↥S → R)
    (he : ∀ t, freeSet G t → moment S u t = moment S v t) (t : Finset (Fin n)) :
    moment S u t = moment S v t := by
  induction t using (measure (fun a : Finset (Fin n) ↦ a.card)).wf.induction with
  | h t ih =>
    by_cases ht : freeSet G t
    · exact he t ht
    unfold freeSet at ht
    push Not at ht
    obtain ⟨i,hi,j,hj,hne,hij⟩ := ht
    obtain ⟨c,hc⟩ := hg i j hne hij
    let a := (t.erase i).erase j
    have hj' : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
    have ht' : insert i (insert j a) = t := by
      unfold a
      rw [Finset.insert_erase hj',Finset.insert_erase hi]
    have sz : a.card + 2 = t.card := by
      have h1 := Finset.card_erase_add_one hi
      have h2 := Finset.card_erase_add_one hj'
      unfold a
      omega
    have hbase := ih a (show a.card < t.card by omega)
    rw [← ht',pair_moment S i j c hc,pair_moment S i j c hc,hbase]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    exact ih (insert l a) (show (insert l a).card < t.card by
      have := Finset.card_insert_le l a
      omega)

def restrictWeight (w : ↥S → R) (y : ↥S) (t : Finset (Fin n)) (x : ↥S) :=
  if ∀ i ∈ t, x.val i = y.val i then w x else 0

theorem moments_zero (w : ↥S → R) (h : ∀ t, moment S w t = 0)
    (y : ↥S) (t : Finset (Fin n)) (b : Finset (Fin n)) :
    moment S (restrictWeight S w y t) b = 0 := by
  induction t using Finset.induction_on generalizing b with
  | empty =>
    have he : restrictWeight S w y ∅ = w := by funext x; simp [restrictWeight]
    rw [he,h]
  | @insert i t hi ih =>
    cases hy : y.val i
    · have he (x : ↥S) : restrictWeight S w y (insert i t) x =
          restrictWeight S w y t x - restrictWeight S w y t x * coord S i x := by
        cases hx : x.val i <;> simp [restrictWeight,coord,binaryEmbed,hy,hx]
      unfold moment
      simp only [he,sub_mul,mul_assoc,insert_mon,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((ih b).trans (ih (insert i b)).symm)
    · have he (x : ↥S) : restrictWeight S w y (insert i t) x =
          restrictWeight S w y t x * coord S i x := by
        cases hx : x.val i <;> simp [restrictWeight,coord,binaryEmbed,hy,hx]
      unfold moment
      simp only [he,mul_assoc,insert_mon]
      exact ih (insert i b)

theorem graph_card [NeZero q] (hq : 1 < q) (hg : onGraph S G q) :
    S.card ≤ (freeSets G).card := by
  let F : (↥S → R) → (↥(freeSets G) → R) := fun u t ↦ moment S u t.val
  have hin : Function.Injective F := by
    intro u v h
    have hall := moments_all S G hg u v (fun t ht ↦
      congrFun h ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩)
    have hz (t) : moment S (u-v) t = 0 := by
      simpa only [moment,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using
        sub_eq_zero.mpr (hall t)
    funext y
    have he := moments_zero S (u-v) hz y Finset.univ ∅
    simpa [moment,mon,restrictWeight,← funext_iff,Subtype.val_inj,sub_eq_zero] using he
  have hc := Fintype.card_le_of_injective F hin
  simp only [Fintype.card_fun,Fintype.card_coe,ZMod.card] at hc
  exact (Nat.pow_le_pow_iff_right hq).mp hc

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
