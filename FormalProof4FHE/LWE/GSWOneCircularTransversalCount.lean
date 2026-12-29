import FormalProof4FHE.LWE.GSWOneCircularIntervalFifteenSecurity

/-! # Transversals avoiding all heavily read pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Transversal
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open PrecisionGates (Positions heavy Avoids reads)
open FreeSet (aux amount)
open IntervalFifteen (bias price restoration)
open IntervalCover (noise)
open OuterLWE (value Close)
open DigitSlice (Observers)

/-! ## A single pair among transversals of disjoint groups -/

section

variable {n m a : ℕ}
local notation "Rows" => Finset (Fin n)
local notation "Edge" => Triangle.Index n
local notation "Choice" => Fin m → Fin a
variable (g : Fin m × Fin a ↪ Fin n)

def pick (x : Choice) : Rows := Finset.univ.image fun i ↦ g (i,x i)

theorem pick_size (x : Choice) : (pick g x).card = m := by
  have hh : Function.Injective (fun i ↦ g (i,x i)) :=
    fun i j h ↦ congrArg Prod.fst (g.injective h)
  rw [pick,Finset.card_image_of_injective _ hh,Finset.card_univ,Fintype.card_fin]

theorem unique (x : Choice) (i : Fin m) (v : Fin a) :
    g (i,v) ∈ pick g x ↔ x i = v := by
  constructor
  · intro h
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (g.injective he)
    rfl
  rintro rfl
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem pick_injective : Function.Injective (pick g) := by
  intro x y h
  funext i
  exact (unique g x i (y i)).mp (h.symm ▸ (unique g y i (y i)).mpr rfl)

def hit (u : Edge) : Finset (Fin m → Fin a) :=
  Finset.univ.filter fun x ↦ (Half.pair u).1 ∈ pick g x ∧ (Half.pair u).2 ∈ pick g x

theorem fix_pair (u : Edge) (h : (hit g u).Nonempty) :
    ∃ i j : Fin m, i ≠ j ∧
      ∀ x ∈ hit g u, ∀ y ∈ hit g u, x i = y i ∧ x j = y j := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h₁
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
  refine ⟨i,j,?_,?_⟩
  · intro he
    subst j
    obtain ⟨v,w,hvw,rfl⟩ := Triangle.covers u
    exact hvw.ne (by simpa [Half.pair_rank] using hi.symm.trans hj)
  intro x hx y hy
  obtain ⟨_,hx₁,hx₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,hu,hv⟩ := Finset.mem_filter.mp hy
  rw [← hi,unique] at hx₁ hu
  rw [← hj,unique] at hx₂ hv
  exact ⟨hx₁.trans hu.symm,hx₂.trans hv.symm⟩

end

/-! ## Allowance for complete pairs between groups -/

section

variable {n m a : ℕ}
local notation "Rows" => Finset (Fin n)
local notation "Edge" => Triangle.Index n
variable (g : Fin m × Fin a ↪ Fin n)

theorem hit_le (u : Edge) : (hit g u).card * a^2 ≤ a^m := by
  rcases (hit g u).eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨i,j,hne,h⟩ := fix_pair g u he
  let B := (hit g u) ×ˢ (Finset.univ : Finset (Fin a × Fin a))
  let f := fun p : (Fin m → Fin a) × (Fin a × Fin a) ↦
    fun l ↦ if l = i then p.2.1 else if l = j then p.2.2 else p.1 l
  have ht : B.card ≤ (Finset.univ : Finset (Fin m → Fin a)).card := by
    apply Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _)
    intro p hp q hq he
    obtain ⟨hi,hj⟩ := h _ (Finset.mem_product.mp hp).1 _ (Finset.mem_product.mp hq).1
    apply Prod.ext
    · funext l
      by_cases hl : l = i
      · exact hl ▸ hi
      by_cases hl' : l = j
      · exact hl' ▸ hj
      simpa [f,hl,hl'] using congrFun he l
    exact Prod.ext (by simpa [f] using congrFun he i)
      (by simpa [f,hne.symm] using congrFun he j)
  simpa only [B,Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,pow_two] using ht

def across (E : Finset (Triangle.Index n)) :=
  E.filter fun u ↦ (hit g u).Nonempty

def forbidden (E : Finset (Triangle.Index n)) :=
  (across g E).biUnion (hit g)

theorem ratio (E : Finset (Triangle.Index n)) :
    (forbidden g E).card * a^2 ≤ (across g E).card * a^m := by
  refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun u _ ↦ hit_le g u).trans_eq (by simp)

def usable (E : Finset (Triangle.Index n)) := (forbidden g E)ᶜ.image (pick g)

theorem usable_card (E : Finset (Triangle.Index n)) (ha : 0 < a)
    (h : 2*(across g E).card ≤ a^2) : a^m ≤ 2*(usable g E).card := by
  have hb : 2*(forbidden g E).card ≤ a^m := by
    apply le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
    nlinarith only [ratio g E,Nat.mul_le_mul_right (a^m) h]
  rw [usable,Finset.card_image_of_injective _ (pick_injective g),Finset.card_compl,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  omega

theorem allowed (E : Finset (Triangle.Index n)) {A : Rows} (h : A ∈ usable g E) :
    A.card = m ∧ ∀ u ∈ E, (Half.pair u).1 ∈ A → (Half.pair u).2 ∉ A := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  refine ⟨pick_size g x,?_⟩
  intro u hu hi hj
  have hh : x ∈ hit g u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩
  exact Finset.mem_compl.mp hx (Finset.mem_biUnion.mpr
    ⟨u,Finset.mem_filter.mpr ⟨hu,⟨x,hh⟩⟩,hh⟩)

end

end FormalProof4FHE.LWE.GSWOneCircular.Transversal
