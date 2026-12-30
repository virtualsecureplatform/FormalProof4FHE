import FormalProof4FHE.LWE.GSWOneCircularMajorityBasisAlgebra

/-! # Polynomial multiplication and spanning on a subset of the cube -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MajorityBasis
open Finset

/-! ## Binary polynomials over a specified input family -/

section
local notation "K" => ZMod 2
variable {X Y : Type}

/-- Arithmetic degree over a specified set of binary input functions. -/
inductive Degree (V : Set (X → K)) : ℕ → (X → K) → Prop
  | const (r : ℕ) (c : K) : Degree V r (fun _ ↦ c)
  | var {f : X → K} (hf : f ∈ V) : Degree V 1 f
  | plus {r : ℕ} {f g : X → K} (hf : Degree V r f) (hg : Degree V r g) :
      Degree V r (fun x ↦ f x + g x)
  | times {r u : ℕ} {f g : X → K} (hf : Degree V r f) (hg : Degree V u g) :
      Degree V (r+u) (fun x ↦ f x * g x)
  | mono {r u : ℕ} {f : X → K} (hf : Degree V r f) (h : r ≤ u) : Degree V u f

theorem subst {V : Set (X → K)} {W : Set (Y → K)}
    {r : ℕ} {f : X → K} (hf : Degree V r f) (g : Y → X)
    (h : ∀ f ∈ V, Degree W 1 (fun y ↦ f (g y))) :
    Degree W r (fun y ↦ f (g y)) := by
  induction hf with
  | const r c => exact .const r c
  | var hv => exact h _ hv
  | plus _ _ ih ig => exact .plus ih ig
  | times _ _ ih ig => exact .times ih ig
  | mono _ hu ih => exact .mono ih hu

end

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "Point" => Fin t → Finset (Fin (2*m+1))
local notation "Tag" => Finset (Fin t)

def bits (m t : ℕ) : Set ((Fin t → Finset (Fin (2*m+1))) → K) :=
  {f | ∃ (i : Fin t) (j : Fin (2*m+1)), f = input i j}

theorem extend {d r u : ℕ} {A B : Point} {S T : Tag} (h : Reach d r A S B T)
    (hr : r ≤ u) : Reach d u A S B T := by
  constructor
  · intro i
    exact (h.degree i).trans (by omega)
  · exact h.growth.trans (by omega)
  · exact fun he ↦ (h.change he).trans (by omega)
  exact fun i hi hx ↦ h.safe i hi (by omega)

end

/-! ## Multiplication by one variable with prescribed output span -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "I" => Fin t
local notation "Point" => Fin t → Finset (Fin (2*m+1))
local notation "Tag" => Finset (Fin t)

variable {E : Type} (M : Submodule K (E → K))

theorem variable_into (X : E → Point) {A : Point} (ha : Small A) (S : Tag) (i : I) (j : Fin (2*m+1))
    (d : ℕ) (g : E → K) (h : ∀ B T, Small B → Reach d 1 A S B T →
      (fun x ↦ g x * term B T (X x)) ∈ M) :
    (fun x ↦ g x * term A S (X x) * input i j (X x)) ∈ M := by
  simp only [mul_assoc,multiply]
  by_cases hi : (insert j (A i)).card ≤ m
  · exact h _ _ (adjust ha i _ hi) (small_step d A S i j)
  have hi' := ha i
  have hu := card_insert_le j (A i)
  have he : (insert j (A i)).card = m+1 := by omega
  have hm : (A i).card = m := by omega
  have eq : (fun x ↦ g x * term (Function.update A i (insert j (A i))) S (X x)) =
      ∑ b ∈ (insert j (A i)).powerset.erase (insert j (A i)),
        fun x ↦ g x * term (Function.update A i b) (insert i S) (X x) := by
    funext x
    rw [expansion _ _ _ _ he,mul_sum]
    simp only [Finset.sum_apply]
  rw [eq]
  refine M.sum_mem fun b hb ↦ ?_
  obtain ⟨hn,hb⟩ := mem_erase.mp hb
  have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hb,hn⟩)
  exact h _ _ (adjust ha i b (by omega)) (large_step d A S i hm (by omega))

end

/-! ## Controlled expansion under multiplication by a low-degree polynomial -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "Point" => Fin t → Finset (Fin (2*m+1))
local notation "Tag" => Finset (Fin t)

variable {E : Type} (M : Submodule K (E → K))

theorem polynomial_into (X : E → Point) (d : ℕ) {r : ℕ} {f : (Point) → K}
    (hf : Degree (bits m t) r f) {A : Point} (ha : Small A) (S : Tag) (g : E → K)
    (h : ∀ B T, Small B → Reach d r A S B T → (fun x ↦ g x * term B T (X x)) ∈ M) :
    (fun x ↦ g x * term A S (X x) * f (X x)) ∈ M := by
  induction hf generalizing A S g with
  | const r c =>
    have hh := M.smul_mem c (h A S ha (stay d r A S))
    simpa only [Pi.smul_def,smul_eq_mul,mul_comm c] using! hh
  | var hv =>
    obtain ⟨i,j,rfl⟩ := hv
    exact variable_into M X ha S i j d g h
  | plus _ _ ih ig =>
    simp only [mul_add]
    exact M.add_mem (ih ha S g h) (ig ha S g h)
  | @times r u a b _ _ ih ig =>
    have he (x : E) : g x * term A S (X x) * (a (X x) * b (X x)) =
        (g x * b (X x)) * term A S (X x) * a (X x) := by ring
    simp_rw [he]
    refine ih ha S (fun x ↦ g x * b (X x)) ?_
    intro B T hb hr
    have hh := ig hb T g (fun C U hc hu ↦ h C U hc (trans hr hu))
    simpa only [mul_right_comm (g _) (b _)] using! hh
  | mono _ hu ih =>
    exact ih ha S g (fun B T hb hr ↦ h B T hb (extend hr hu))

end

/-! ## Point indicators are binary polynomials -/

section
local notation "K" => ZMod 2

theorem product {X α : Type} {V : Set (X → K)} (s : Finset α)
    {r : ℕ} {f : α → X → K} (h : ∀ i, Degree V r (f i)) :
    Degree V (s.card*r) (fun x ↦ ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _ _
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,prod_insert hi,Nat.succ_mul,add_comm (s.card*r)]
    exact .times (h i) ih

theorem every {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] [Decidable (∀ i, P i)] :
    (∏ i, if P i then (1:K) else 0) = if ∀ i, P i then 1 else 0 := by
  by_cases h : ∀ i, P i
  · simp [h]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [hi])

end

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "I" => Fin t
local notation "Point" => Fin t → Finset (Fin (2*m+1))

def equalAt (A : Point) (i : I) (j : Fin (2*m+1)) (X : Point) : K :=
  if j ∈ X i ↔ j ∈ A i then 1 else 0

theorem equal_degree (A : Point) (i : I) (j : Fin (2*m+1)) :
    Degree (bits m t) 1 (equalAt A i j) := by
  have hh : Degree (bits m t) 1 (input i j) := .var ⟨i,j,rfl⟩
  by_cases h : j ∈ A i
  · have he : equalAt A i j = input i j := by funext X; simp [equalAt,h,input,bit]
    exact he.symm ▸ hh
  have he : equalAt A i j = fun X ↦ 1 + input i j X := by
    funext X
    by_cases hb : j ∈ X i <;> simp [equalAt,h,hb,input,bit,twice]
  rw [he]
  exact .plus (.const _ _) hh

theorem point (A : Point) :
    Degree (bits m t) (t*(2*m+1)) (fun X ↦ if X = A then 1 else 0) := by
  have hd := product univ (fun i ↦ product univ (equal_degree A i))
  have he (X : Point) : (∏ i, ∏ j, equalAt A i j X) = (if X = A then 1 else 0) := by
    have hh (i : I) : (∏ j, equalAt A i j X) = (if X i = A i then 1 else 0) := by
      have h := every (fun j ↦ j ∈ X i ↔ j ∈ A i)
      simpa only [equalAt,← Finset.ext_iff] using! h
    simp_rw [hh]
    simpa only [← funext_iff] using! every (fun i ↦ X i = A i)
  simpa only [he,card_univ,Fintype.card_fin,mul_one] using hd

end

/-! ## Spanning all functions on an arbitrary subset of inputs -/

section
variable {m t : ℕ}
local notation "K" => ZMod 2
local notation "Block" => Finset (Fin (2*m+1))
local notation "I" => Fin t
local notation "Point" => Fin t → Finset (Fin (2*m+1))

theorem spans {E : Type} [Fintype E] (M : Submodule K (E → K))
    (X : E → Point) (hx : Function.Injective X)
    (h : ∀ A S, Small A → (fun x ↦ term A S (X x)) ∈ M) : M = ⊤ := by
  have hi (y : E) : (fun x ↦ if x = y then (1:K) else 0) ∈ M := by
    have he : Small (fun _ : I ↦ (∅ : Block)) := by intro i; simp
    have ht := polynomial_into M X 0 (point (X y)) he ∅ (fun _ ↦ 1)
      (fun B T hb _ ↦ by simpa only [one_mul] using! h B T hb)
    simpa only [unit,one_mul,hx.eq_iff] using! ht
  refine top_unique fun f _ ↦ ?_
  have hh := M.sum_mem (t := univ) (fun y _ ↦ M.smul_mem (f y) (hi y))
  have he : (∑ y, f y • (fun x ↦ if x = y then (1:K) else 0)) = f := by
    funext x
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rwa [he] at hh

end

end FormalProof4FHE.LWE.GSWOneCircular.MajorityBasis
