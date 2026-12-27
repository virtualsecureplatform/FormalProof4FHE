import FormalProof4FHE.LWE.GSWOneCircularBoxReportsRefinement

/-! # Adaptive Boolean questions on packed words of a reversible encoding -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BoxReports
open Prediction NativeMoment

/-! ## Adaptive questions on one word at a time -/

section

variable {n v w : ℕ} {I : Type}
local notation "X" => Bits n
local notation "D" => Fin (2^w)
local notation "Words" => Fin n → Fin (2^w)
local notation "Code" => Bits n ↪ (Fin n → Fin (2^w))
local notation "Fn" => Bits n → ℝ
local notation "Grid" => Fin n → Finset (Fin (2^w))

/-- Charge a bit for a predicate of one word. Its index and predicate
may depend on every earlier answer, with arbitrarily many revisits. -/
inductive Tree (E : Code) : ℕ → (Bits n → ℝ) → Prop
  | done {v : ℕ} (a : ℝ) (ha : |a| ≤ 1) : Tree E v (fun _ ↦ a)
  | ask {v : ℕ} (i : Fin n) (p : Fin (2^w) → Bool)
      {H : Bool → Bits n → ℝ} (h : ∀ j, Tree E v (H j)) :
      Tree E (v+1) (fun x ↦ H (p (E x i)) x)

noncomputable def keep (B : Grid) (i : Fin n) (p : D → Bool) (j : Bool) : Grid :=
  fun t ↦ if t = i then (B t).filter (fun x ↦ p x = j) else B t

theorem keep_iff (B : Grid) (i : Fin n) (p : D → Bool) (j : Bool) (z : Words) :
    (∀ t, z t ∈ keep B i p j t) ↔ (∀ t, z t ∈ B t) ∧ p (z i) = j := by
  constructor
  · intro h
    have ht := h i
    simp only [keep,ite_true,Finset.mem_filter] at ht
    refine ⟨fun t ↦ ?_,ht.2⟩
    by_cases he : t = i
    · exact he.symm ▸ ht.1
    simpa only [keep,ite_eq_right he] using h t
  rintro ⟨h,he⟩ t
  by_cases hi : t = i
  · subst t
    simp [keep,h i,he]
  simpa only [keep,ite_eq_right hi] using h t

theorem keep_space (E : Code) (B : Grid) (i : Fin n) (p : D → Bool) (j : Bool) (x : X) :
    x ∈ space E (keep B i p j) ↔ x ∈ space E B ∧ p (E x i) = j := by
  rw [space_iff,space_iff,keep_iff]

theorem keep_full {E : Code} {B : Grid} (h : Full E B) (i : Fin n) (p : D → Bool) (j : Bool) :
    Full E (keep B i p j) :=
  fun z hz ↦ h z ((keep_iff B i p j z).mp hz).1

theorem Tree.trace {E : Code} {J : Fn} (hn : 0 < n) (h : Tree E v J) :
    (∀ x, |J x| ≤ 1) ∧ ∃ L : X → Bits v, (∀ x y, L y = L x → J y = J x) ∧
      ∀ B : Grid, Full E B → ∃ H : Bits v → Grid, ∀ z,
        Full E (H z) ∧ ∀ y, y ∈ space E (H z) ↔ y ∈ space E B ∧ L y = z := by
  induction h with
  | @done v a ha =>
    let z : Bits v := fun _ ↦ false
    refine ⟨fun _ ↦ ha,fun _ ↦ z,fun _ _ _ ↦ rfl,fun B hb ↦ ?_⟩
    refine ⟨fun t ↦ if z = t then B else fun _ ↦ ∅,fun t ↦ ?_⟩
    by_cases ht : z = t
    · subst t
      simp [hb]
    have hi : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    simp [ht,Full,space_iff]
  | @ask v i p H _ ih =>
    choose L hl ht using fun j ↦ (ih j).2
    let f := fun x ↦ p (E x i)
    refine ⟨fun x ↦ (ih (f x)).1 x,fun x ↦ Fin.cons (f x) (L (f x) x),?_,fun B hb ↦ ?_⟩
    · intro x y he
      have he₀ : f y = f x := by simpa using congrFun he 0
      have he₁ : L (f y) y = L (f x) x := by
        funext t
        simpa using congrFun he t.succ
      rw [he₀] at he₁
      change H (f y) y = H (f x) x
      rw [he₀]
      exact hl _ x y he₁
    choose A ha using fun j ↦ ht j _ (keep_full hb i p j)
    refine ⟨fun z ↦ A (z 0) (Fin.tail z),fun z ↦ ⟨(ha _ _).1,fun y ↦ ?_⟩⟩
    rw [(ha _ _).2,keep_space]
    change (_ ∧ f y = z 0) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨hy,he⟩,hz⟩
      exact ⟨hy,by dsimp only; rw [he,hz,Fin.cons_self_tail]⟩
    rintro ⟨hy,he⟩
    have he₀ : f y = z 0 := by simpa using congrFun he 0
    refine ⟨⟨hy,he₀⟩,?_⟩
    rw [← he₀]
    exact funext fun t ↦ by simpa [Fin.tail] using congrFun he t.succ

def ProductCode (E : Code) :=
  ∃ B : Grid, Full E B ∧ ∀ x, x ∈ space E B

theorem Tree.boxes (E : I → Code) (i : I) (hn : 0 < n)
    (hp : ProductCode (E i)) {J : Fn} (h : Tree (E i) v J) : Boxes E v J := by
  obtain ⟨B,hb,hm⟩ := hp
  obtain ⟨hj,L,hl,ht⟩ := h.trace hn
  obtain ⟨A,ha⟩ := ht _ hb
  refine ⟨hj,Bits v,inferInstance,L,fun _ ↦ i,A,by simp [Bits],hl,fun x ↦
    ⟨(ha _).1,?_⟩⟩
  ext y
  rw [fiber_iff,(ha _).2,and_iff_right (hm y)]

end

/-! ## Packing an arbitrary partition of a reversible binary encoding -/

section

variable {n w : ℕ}
local notation "D" => Fin (2^w)
local notation "Code" => Bits n ↪ (Fin n → Fin (2^w))

/-- A word of width at most w, possibly zero, at each slot. The slots
with nonzero width partition the n positions after recoding. -/
structure Layout (n w : ℕ) where
  width : Fin n → ℕ
  cap : ∀ i, width i ≤ w
  order : ((i : Fin n) × Fin (width i)) ≃ Fin n
  recode : Equiv.Perm (Bits n)

namespace Layout

variable (A : Layout n w)

noncomputable def book (i : Fin n) : Bits (A.width i) ↪ D :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Bits (A.width i)) = 2^(A.width i) by
    simp [Bits])).toEmbedding.trans
      (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (A.cap i)))

noncomputable def pack : Code where
  toFun x i := A.book i (fun j ↦ A.recode x (A.order ⟨i,j⟩))
  inj' := by
    intro x y he
    apply A.recode.injective
    funext j
    obtain ⟨⟨i,t⟩,rfl⟩ := A.order.surjective j
    exact congrFun ((A.book i).injective (congrFun he i)) t

end Layout

theorem Layout.product (A : Layout n w) : ProductCode A.pack := by
  refine ⟨fun i ↦ Finset.univ.image (A.book i),?_,fun x ↦ (space_iff _ _ _).mpr ?_⟩
  · intro z hz
    have he (i) : ∃ t, A.book i t = z i := by
      obtain ⟨t,_,ht⟩ := Finset.mem_image.mp (hz i)
      exact ⟨t,ht⟩
    choose t ht using he
    let y : Bits n := fun j ↦ t (A.order.symm j).1 (A.order.symm j).2
    refine ⟨A.recode.symm y,?_⟩
    funext i
    change A.book i (fun j ↦ A.recode _ (A.order ⟨i,j⟩)) = _
    rw [← ht i]
    congr 1
    funext j
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun a ↦ t a.1 a.2) (A.order.symm_apply_apply ⟨i,j⟩)
  intro i
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem Layout.read (A : Layout n w) (i : Fin n) (p : Bits (A.width i) → Bool) :
    ∃ f : D → Bool, ∀ x, f (A.pack x i) = p (fun j ↦ A.recode x (A.order ⟨i,j⟩)) := by
  refine ⟨fun d ↦ p (Function.invFun (A.book i) d),fun x ↦ ?_⟩
  exact congrArg p (Function.leftInverse_invFun (A.book i).injective _)

end

end FormalProof4FHE.LWE.GSWOneCircular.BoxReports
