module
public import FormalProof4FHE.HasteBoots.HayateSwitchCollapse

@[expose] public section
/-! Initial multirow targets and the boundary between a sequence of folds and the next code switch. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] [Fintype I] [Fintype E] [Fintype J] {d m t A : ℕ}
variable {C : I → (J → E) →ₗ[E] E} {e : J → Bits m} {z : Tape m t E}

omit [Fintype E] in
theorem mix_few (u v : Bits (d+1) → E) (ne : u ≠ v) :
    Few 1 (fun x => mixRows u x = mixRows v x) := by
  intro s h
  apply card_le_one.mpr
  intro x hx y hy
  by_contra diff
  apply ne
  funext r
  let a := u (Fin.cons false (Fin.tail r))
  let b := u (Fin.cons true (Fin.tail r))
  let c := v (Fin.cons false (Fin.tail r))
  let f := v (Fin.cons true (Fin.tail r))
  have same (t : E) (ht : t ∈ s) : line a (b-a) t = line c (f-c) t :=
    congrFun (h t ht) (Fin.tail r)
  obtain ⟨l,r'⟩ := recover diff (same x hx) (same y hy)
  rw [l] at r'
  have u1 : b = f := by simpa using congrArg (· + c) r'
  have hr : Fin.cons (r 0) (Fin.tail r) = r := Fin.cons_self_tail r
  cases bit : r 0
  · rw [bit] at hr
    simpa only [a,c,hr] using l
  · rw [bit] at hr
    simpa only [b,f,hr] using u1

theorem head_step {y : Table I (d+1) E} (cap : A ≤ Fintype.card I)
    (ok : Clean C A e z y) (r : Table (Fin t) (d+1) E) (w : J → E) (v : Bits (d+1) → E) :
    Few (max (M I A) 1) (fun x =>
      Supports C A e z (fold y x) (fold r x) (fun a => targets w a = mixRows v x) ∧
      ¬ Supports C A e z y r (fun a => targets w a = v)) := by
  apply fold_pullback cap ok r
  intro a ne
  exact (mix_few (targets w a) v ne).mono le_rfl fun x eq => (targets_fold w a x).symm.trans eq

def Leaf (C : I → (J → E) →ₗ[E] E) (A : ℕ) (e : J → Bits m) (z : Tape m t E)
    (y : I → E) (r : Fin t → E) (w : J → E) (v : E) :=
  ∃ a, A ≤ (univ.filter fun i => C i a = y i).card ∧
    (∀ j, point e (z j) a = r j) ∧ dot w a = v

theorem zero_leaf {y : Table I 0 E} {r : Table (Fin t) 0 E} {w : J → E} {v : E}
    (h : Leaf C A e z (fun i => y i default) (fun j => r j default) w v) :
    Supports C A e z y r (fun a => dot w (fun j => a j default) = v) := by
  obtain ⟨a,ha,hr,hw⟩ := h
  refine ⟨fun j _ => a j,⟨?_,?_⟩,hw⟩
  · refine mem_filter.mpr ⟨mem_univ _,ha.trans (card_le_card ?_)⟩
    intro i hi
    obtain ⟨mem,eq⟩ := mem_filter.mp hi
    refine (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem,?_⟩
    funext b
    rw [Subsingleton.elim b default]
    exact eq
  · funext j b
    rw [Subsingleton.elim b default]
    exact hr j

theorem zero_targets {y : Table I 0 E} {r : Table (Fin t) 0 E} {w : J → E}
    {v : Bits 0 → E} {γ : Fin 0 → E}
    (h : Leaf C A e z (collapse γ y) (collapse γ r) w (combine γ v)) :
    Supports C A e z y r (fun a => targets w a = v) := by
  rw [combine_zero] at h
  obtain ⟨a,ha,hw⟩ := zero_leaf (y := y) (r := r) h
  refine ⟨a,ha,?_⟩
  funext b
  rw [Subsingleton.elim b default]
  exact hw

theorem zero_total {y : Table I 0 E} {r : Table (Fin t) 0 E} {w : Table J 0 E}
    {v : E} {γ : Fin 0 → E}
    (h : Leaf C A e z (collapse γ y) (collapse γ r) (collapse γ w) v) :
    Supports C A e z y r (fun a => total w a = v) := by
  obtain ⟨a,ha,hw⟩ := zero_leaf (y := y) (r := r) h
  exact ⟨a,ha,(total_zero w a).trans hw⟩


end
end FormalProof4FHE.HasteBoots.HayateSwitch
