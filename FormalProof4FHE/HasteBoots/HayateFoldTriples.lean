module
public import FormalProof4FHE.HasteBoots.HayateAffineFold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Abel

@[expose] public section
/-!
# Noncollinear triples in a fold

The counting step of Guruswami and Zheng, Lemma E.5. Count unordered
subsets so that the bound can be used directly with the sampling event.
-/
namespace FormalProof4FHE.HasteBoots.HayateAffineFold
open Finset
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def straight (v : F → V) (s : Finset F) := ∃ a b, ∀ z ∈ s, v z = line a b z

def bent (v : F → V) (s : Finset F) :=
  s.powerset.filter fun u => u.card = 3 ∧ ¬ straight v u

def slope (v : F → V) (p x : F) := (x-p)⁻¹ • (v x - v p)

theorem slope_eq (v : F → V) {p x : F} (h : x ≠ p) (a b : V)
    (hp : v p = line a b p) (hx : v x = line a b x) : slope v p x = b := by
  unfold slope
  rw [hp,hx,line,line,add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr h)]

theorem on_line (v : F → V) (p x : F) (b : V) (h : slope v p x = b) :
    v x = line (v p - p • b) b x := by
  by_cases he : x = p
  · subst x
    simp [line]
  have e : (x-p) • b = v x - v p := by
    rw [← h,slope,smul_inv_smul₀ (sub_ne_zero.mpr he)]
  rw [sub_smul] at e
  unfold line
  calc
    _ = v p + (v x - v p) := by abel
    _ = _ := by rw [← e]; abel

theorem seed {v : F → V} {s : Finset F} (h : ¬ straight v s) :
    ∃ u ∈ bent v s, u ⊆ s := by
  obtain ⟨p,hp⟩ := s.nonempty_iff_ne_empty.mpr (by
    rintro rfl
    exact h ⟨0,0,by simp⟩)
  obtain ⟨x,hx,ne⟩ : ∃ x ∈ s, x ≠ p := by
    by_contra! all
    exact h ⟨v p,0,fun z hz => by simp [line,all z hz]⟩
  obtain ⟨y,hy,e,hd⟩ : ∃ y ∈ s, y ≠ p ∧ slope v p y ≠ slope v p x := by
    by_contra! all
    refine h ⟨v p - p • slope v p x,slope v p x,fun z hz => ?_⟩
    by_cases dz : z = p
    · simp [dz,line]
    exact on_line v p z _ (all z hz dz)
  have yx : y ≠ x := by rintro rfl; exact hd rfl
  have sub : ({p,x,y} : Finset F) ⊆ s := by simp [insert_subset_iff,hp,hx,hy]
  refine ⟨_,mem_filter.mpr ⟨mem_powerset.mpr sub,by simp [ne.symm,e.symm,yx.symm],?_⟩,sub⟩
  rintro ⟨a,b,H⟩
  apply hd
  rw [slope_eq v e a b (H p (by simp)) (H y (by simp)),
    slope_eq v ne a b (H p (by simp)) (H x (by simp))]

theorem growth {v : F → V} {s : Finset F} (h : ¬ straight v s) {p : F} (hp : p ∉ s) :
    s.card - 1 + (bent v s).card ≤ (bent v (insert p s)).card := by
  obtain ⟨x,hx⟩ := s.nonempty_iff_ne_empty.mpr (by
    rintro rfl
    exact h ⟨0,0,by simp⟩)
  obtain ⟨y,hy,diff⟩ : ∃ y ∈ s, slope v p y ≠ slope v p x := by
    by_contra! all
    exact h ⟨_,_,fun z hz => on_line v p z _ (all z hz)⟩
  let partner := fun z => if slope v p z = slope v p x then y else x
  let tri := fun z => ({p,z,partner z} : Finset F)
  have neq (z) : slope v p z ≠ slope v p (partner z) := by
    unfold partner
    split
    · exact fun e => diff (e.symm.trans (by assumption))
    · assumption
  have inj : Set.InjOn tri ↑(s.erase x) := by
    intro z hz u hu eq
    obtain ⟨zx,zs⟩ := mem_erase.mp hz
    obtain ⟨ux,us⟩ := mem_erase.mp hu
    have zu : z ∈ tri u := eq ▸ (show z ∈ tri z by simp [tri])
    have uz : u ∈ tri z := eq.symm ▸ (show u ∈ tri u by simp [tri])
    by_contra d
    simp [tri,show z ≠ p from ne_of_mem_of_not_mem zs hp,d] at zu
    simp [tri,show u ≠ p from ne_of_mem_of_not_mem us hp,Ne.symm d] at uz
    unfold partner at zu uz
    split at zu <;> split at uz <;> grind
  have dis : Disjoint ((s.erase x).image tri) (bent v s) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    exact hp ((mem_powerset.mp (mem_filter.mp hb).1) (by simp [tri]))
  rw [← card_erase_of_mem hx,← card_image_of_injOn inj, ← card_union_of_disjoint dis]
  apply card_le_card
  intro a ha
  rcases mem_union.mp ha with new | old
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp new
    have zs := (mem_erase.mp hz).2
    have ps : partner z ∈ s := by unfold partner; split <;> assumption
    have zp := ne_of_mem_of_not_mem zs hp
    have pp := ne_of_mem_of_not_mem ps hp
    have nz : z ≠ partner z := fun e => neq z (congrArg (slope v p) e)
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_⟩
    · simp [tri,insert_subset_iff,zs,ps]
    · simp [tri,zp.symm,pp.symm,nz]
    · rintro ⟨a,b,H⟩
      apply neq z
      rw [slope_eq v zp a b (H p (by simp [tri])) (H z (by simp [tri])),
          slope_eq v pp a b (H p (by simp [tri])) (H _ (by simp [tri]))]
  · obtain ⟨m,k⟩ := mem_filter.mp old
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp m).trans (subset_insert _ _)),k⟩

theorem count {v : F → V} {s : Finset F} (h : ¬ straight v s) :
    (s.card - 1).choose 2 ≤ (bent v s).card := by
  obtain ⟨u,hu,sub⟩ := seed h
  obtain ⟨_,sz,ns⟩ := mem_filter.mp hu
  suffices aux : ∀ d : Finset F, Disjoint d u →
      ((d ∪ u).card - 1).choose 2 ≤ (bent v (d ∪ u)).card by
    simpa [sdiff_union_of_subset sub] using aux (s \ u) sdiff_disjoint
  intro d
  induction d using Finset.induction_on with
  | empty =>
    intro _
    rw [empty_union,sz]
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),sz,ns⟩⟩
  | @insert p d hp ih =>
    intro dis
    obtain ⟨pu,du⟩ := disjoint_insert_left.mp dis
    have fresh : p ∉ d ∪ u := by simp [hp,pu]
    have sub' : u ⊆ d ∪ u := subset_union_right
    have more := growth (v := v) (fun ⟨a,b,k⟩ =>
      ns ⟨a,b,fun i hi => k i (sub' hi)⟩) fresh
    have enough := card_le_card sub'
    rw [insert_union, card_insert_of_notMem fresh, Nat.add_sub_cancel]
    conv_lhs => arg 1; rw [show (d ∪ u).card = ((d ∪ u).card - 1).succ by omega]
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    exact (Nat.add_le_add_left (ih du) _).trans more

end
end FormalProof4FHE.HasteBoots.HayateAffineFold
