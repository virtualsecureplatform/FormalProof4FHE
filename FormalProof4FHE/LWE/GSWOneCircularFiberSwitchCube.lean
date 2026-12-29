import FormalProof4FHE.LWE.GSWOneCircularMaskLayersSecurity

/-! # Uniform unary key substitutions within each class of labels -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FiberSwitch
open Prediction
open LeftoverHash (binarySubsetSum)
open NativeCube (PullsBack)
open BooleanRestriction (Wiring Literal)

/-! ## Permuting within a label while moving every nonsingleton class -/

section

variable {A B : Type} [Fintype A]

theorem cycle_exists (A : Type) [Fintype A] :
    ∃ π : Equiv.Perm A, ∀ x, π x = x → ∀ y, x = y := by
  by_cases h : Fintype.card A ≤ 1
  · exact ⟨Equiv.refl A,fun x _ ↦ Fintype.card_le_one_iff.mp h x⟩
  obtain ⟨m,hm⟩ : ∃ m, Fintype.card A = m+2 := ⟨Fintype.card A - 2,by omega⟩
  let e := Fintype.equivFinOfCardEq hm
  let p := Equiv.addRight (1:Fin (m+2))
  refine ⟨(e.trans p).trans e.symm,fun x hx ↦ ?_⟩
  have he : e x + 1 = e x := by
    change e.symm (p (e x)) = x at hx
    exact e.symm_apply_eq.mp hx
  have hz : (1:Fin (m+2)) = 0 := add_left_cancel (he.trans (add_zero _).symm)
  have hv := congrArg Fin.val hz
  simp at hv

theorem permute (c : A → B) :
    ∃ π : Equiv.Perm A, (∀ x, c (π x) = c x) ∧
      ∀ x, π x = x → ∀ y, c y = c x → x = y := by
  choose p hp using fun b : B ↦ cycle_exists {x // c x = b}
  let e := Equiv.sigmaFiberEquiv c
  let π := (e.symm.trans (Equiv.sigmaCongrRight p)).trans e
  refine ⟨π,fun x ↦ (p (c x) ⟨x,rfl⟩).property,fun x hx y hy ↦ ?_⟩
  have he : p (c x) ⟨x,rfl⟩ = ⟨x,rfl⟩ := Subtype.ext hx
  exact congrArg Subtype.val (hp (c x) _ he ⟨y,hy⟩)

noncomputable def step (c : A → B) := (permute c).choose

theorem preserve (c : A → B) (x : A) : c (step c x) = c x :=
  (permute c).choose_spec.1 x

theorem count [Fintype B] (c : A → B) :
    (Finset.univ.filter fun x ↦ step c x = x).card ≤ Fintype.card B := by
  let s := Finset.univ.filter fun x ↦ step c x = x
  refine le_trans (le_of_eq (Fintype.card_coe s).symm)
    (Fintype.card_le_of_injective (fun x : s ↦ c x) ?_)
  intro x y h
  exact Subtype.ext ((permute c).choose_spec.2 x
    (Finset.mem_filter.mp x.property).2 y h.symm)

end

/-! ## Switching disjoint key blocks while keeping their labels constant -/

section

variable {N n h r d : ℕ} {B : Type}
local notation "layout" => (Fin n × Fin h ⊕ Fin r) ≃ Fin N
local notation "grid" => (Fin n → Bits h) × Bits r
local notation "labels" => Fin n → Bits h → B
local notation "keys" => Bits N
local notation "free" => Bits n

def rows (e : layout) : keys ≃ grid :=
  ((e.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))

noncomputable def move (c : labels) (x : free) : Equiv.Perm ((Fin n → Bits h) × Bits r) :=
  Equiv.prodCongr (Equiv.piCongrRight fun i ↦
    if x i then step (c i) else Equiv.refl _) (Equiv.refl _)

noncomputable def shuffle (e : layout) (c : labels) (x : free) : Equiv.Perm keys :=
  ((rows e).trans (move c x)).trans (rows e).symm

noncomputable def cube (e : layout) (c : labels) (s : keys) (x : free) : keys :=
  shuffle e c x s

theorem uniform (e : layout) (c : labels) : NativeSlice.Uniform (cube e c) := by
  intro F
  rw [Finset.expect_comm]
  conv_lhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := free)) (𝔼 s, F s)]
  exact Finset.expect_congr rfl fun x _ ↦
    (Fintype.expect_equiv (shuffle e c x) (fun s ↦ F (cube e c s x)) F fun _ ↦ rfl).symm

theorem row (e : layout) (c : labels) (s : keys) (x : free) (i : Fin n) :
    (rows e (cube e c s x)).1 i =
      if x i then step (c i) ((rows e s).1 i) else (rows e s).1 i := by
  change (rows e ((rows e).symm (move c x (rows e s)))).1 i = _
  rw [Equiv.apply_symm_apply]
  change (if x i then step (c i) else Equiv.refl _) _ = _
  split <;> rfl

theorem tail (e : layout) (c : labels) (s : keys) (x : free) (j : Fin r) :
    cube e c s x (e (.inr j)) = s (e (.inr j)) := by
  change (rows e ((rows e).symm (move c x (rows e s)))).2 j = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem wiring (e : layout) (c : labels) (s : keys) : Wiring (cube e c s) := by
  intro j
  obtain ⟨⟨i,a⟩|b,rfl⟩ := e.surjective j
  · change Literal (fun x ↦ (rows e (cube e c s x)).1 i a)
    simp only [row]
    exact Literal.bit i fun u ↦
      (if u then step (c i) ((rows e s).1 i) else (rows e s).1 i) a
  · simp only [tail]
    exact Literal.const _

def Full (e : layout) (c : labels) (s : keys) :=
  ∀ i, step (c i) ((rows e s).1 i) ≠ (rows e s).1 i

theorem systematic {e : layout} {c : labels} {s : keys} (hs : Full e c s) :
    NativeSlice.Systematic (fun x ↦ Parity.combine s (cube e c s x)) := by
  intro i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hs i)
  refine ⟨e (.inl (i,j)),fun x ↦ ?_⟩
  change ((rows e s).1 i j ^^ (rows e (cube e c s x)).1 i j) = x i
  rw [row]
  generalize (rows e s).1 i = a at *
  cases x i <;> simp
  cases he : a j <;> cases hf : step (c i) a j <;> simp_all

theorem lift (G : Type) [AddCommGroup G] {e : layout} {c : labels} {s : keys}
    (hs : Full e c s) : PullsBack G (cube e c s) := by
  intro T
  obtain ⟨U,b,he⟩ := NativeSlice.systematic_lift G (systematic hs) T
  refine ⟨NativeHybrid.negate s U,b - binarySubsetSum U s,fun x ↦ ?_⟩
  have h := NativeHybrid.subset_shift s (Parity.combine s (cube e c s x)) U
  rw [he,show Parity.combine s (Parity.combine s (cube e c s x)) = cube e c s x by
    funext j; simp [Parity.combine]] at h
  rw [← add_sub_assoc]
  exact eq_sub_of_add_eq h

end

end FormalProof4FHE.LWE.GSWOneCircular.FiberSwitch
