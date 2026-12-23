import FormalProof4FHE.LWE.GSWOneCircularInternalMass

/-! # Counting balanced partitions that keep a fixed matching internal -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal
open Interaction

abbrev Layouts (d b m : ℕ) := (Fin 2 × Fin b) × Fin m ≃ Fin d

variable {d b m : ℕ}
local notation "Rows" => Groups (d.choose 2)

def matching (H : Rows) : Prop :=
  ∀ c ∈ H, ∀ z ∈ H, ∀ x, incident c x → incident z x → c = z

def vertices (H : Rows) : Groups d :=
  H.image (fun c ↦ (Half.pair c).1) ∪ H.image (fun c ↦ (Half.pair c).2)

theorem vertices_card (H : Rows) : (vertices H).card ≤ 2*H.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

def same (e : Layouts d b m) (c : Triangle.Index d) : Prop :=
  label e (Half.pair c).1 = label e (Half.pair c).2

open scoped Classical in
noncomputable def good (b m : ℕ) (H : Rows) :=
  Finset.univ.filter fun e : Layouts d b m ↦ ∀ c ∈ H, same e c

def move (c : Triangle.Index d) (p : Layouts d b m × Fin d) : Layouts d b m × Fin m :=
  (p.1.trans (Equiv.swap (Half.pair c).1 p.2), (p.1.symm (Half.pair c).1).2)

def recover (c : Triangle.Index d) (p : Layouts d b m × Fin m) : Layouts d b m × Fin d :=
  let y := p.1 (label p.1 (Half.pair c).2, p.2)
  (p.1.trans (Equiv.swap (Half.pair c).1 y), y)

theorem recover_move (c : Triangle.Index d) (e : Layouts d b m) (y : Fin d)
    (he : same e c) (hy : y ∉ vertices {c}) :
    recover c (move c (e,y)) = (e,y) := by
  have hne : (Half.pair c).2 ≠ (Half.pair c).1 := by
    obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
    rw [Half.pair_rank]
    exact h.ne'
  have hny : (Half.pair c).2 ≠ y := by
    rintro rfl
    simp [vertices] at hy
  unfold same at he
  have hl : label (move c (e,y)).1 (Half.pair c).2 = label e (Half.pair c).1 := by
    rw [he]
    simp [label, move, Equiv.swap_apply_of_ne_of_ne hne hny]
  have hx : (move c (e,y)).1 (label (move c (e,y)).1 (Half.pair c).2,
      (move c (e,y)).2) = y := by
    rw [hl]
    simp [move, label]
  unfold recover
  rw [hx]
  apply Prod.ext
  · ext x
    simp [move]
  rfl

theorem step (b m : ℕ) (H : Rows) (c : Triangle.Index d) (hc : c ∉ H)
    (hm : matching (insert c H)) :
    (good b m (insert c H)).card * ((vertices (insert c H))ᶜ).card ≤
      (good b m H).card * m := by
  classical
  let V := (vertices (insert c H))ᶜ
  suffices ((good b m (insert c H)) ×ˢ V).card ≤
      ((good b m H) ×ˢ (Finset.univ : Finset (Fin m))).card by
    simpa [V] using this
  apply Finset.card_le_card_of_injOn (move c)
  · rintro ⟨e,y⟩ hp
    obtain ⟨he,hy⟩ := Finset.mem_product.mp hp
    have hv := Finset.mem_compl.mp hy
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Finset.mem_univ _⟩
    intro z hz
    have hz' : z ∈ insert c H := Finset.mem_insert_of_mem hz
    have hn (x : Fin d) (hi : incident z x) : x ≠ (Half.pair c).1 ∧ x ≠ y := by
      constructor
      · rintro rfl
        exact hc ((hm z hz' c (Finset.mem_insert_self _ _) _ hi (.inl rfl)) ▸ hz)
      · rintro rfl
        apply hv
        rcases hi with heq | heq
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hz',heq.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz',heq.symm⟩)
    have h₁ := hn _ (.inl rfl)
    have h₂ := hn _ (.inr rfl)
    have h := (Finset.mem_filter.mp he).2 z hz'
    simpa [move, same, label, Equiv.swap_apply_of_ne_of_ne h₁.1 h₁.2,
      Equiv.swap_apply_of_ne_of_ne h₂.1 h₂.2] using h
  · have inv (p : Layouts d b m × Fin d) (hp : p ∈ good b m (insert c H) ×ˢ V) :
        recover c (move c p) = p := by
      obtain ⟨he,hy⟩ := Finset.mem_product.mp hp
      apply recover_move _ _ _ ((Finset.mem_filter.mp he).2 c (Finset.mem_insert_self _ _))
      simp [V, vertices] at hy ⊢
      tauto
    exact fun _ hp _ hq h ↦ (inv _ hp).symm.trans ((congrArg (recover c) h).trans (inv _ hq))

theorem count (b m : ℕ) (hm : 0 < m) (H : Rows) (hh : matching H)
    (hd : b*m + 2*H.card ≤ d) :
    (good b m H).card * b^H.card ≤ Fintype.card (Layouts d b m) := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [good]
  | @insert c H hc ih =>
    have hs := step b m H c hc hh
    have hv := vertices_card (insert c H)
    have hf : b*m ≤ ((vertices (insert c H))ᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hstep : (good b m (insert c H)).card * b ≤ (good b m H).card := by
      apply Nat.le_of_mul_le_mul_right _ hm
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ hf).trans hs
    have hsub : matching H := fun z hz w hw ↦
      hh z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_of_mem hw)
    rw [Finset.card_insert_of_notMem hc] at hd ⊢
    rw [pow_succ', ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hstep).trans (ih hsub (by omega))

end FormalProof4FHE.LWE.GSWOneCircular.Internal
