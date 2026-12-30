module
public import Mathlib.Data.Fintype.BigOperators
public import FormalProof4FHE.HasteBoots.HayateFoldSurvival

@[expose] public section
/-!
# Reduce OOD sampling failures to single nonzero vectors

The discrepancy vector depends only on the pre-sampling triple. The
sampling bound can therefore be instantiated with any linear observation
family having a uniform kernel bound, including a batch of evaluations.
-/
namespace FormalProof4FHE.HasteBoots.HayateAffineFold
open Finset
open scoped Classical
noncomputable section

variable {F V Y T : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y]

theorem discrepancy {v : F → V} {u : Finset F} (ne : ¬ straight v u) :
    ∃ d : V, d ≠ 0 ∧ ∀ read : V →ₗ[F] Y, straight (fun z => read (v z)) u → read d = 0 := by
  obtain ⟨p,hp⟩ := u.nonempty_iff_ne_empty.mpr (by
    rintro rfl
    exact ne ⟨0,0,by simp⟩)
  obtain ⟨x,hx,dx⟩ : ∃ x ∈ u, x ≠ p := by
    by_contra! all
    exact ne ⟨v p,0,fun z hz => by simp [line,all z hz]⟩
  let b := slope v p x
  let a := v p - p • b
  obtain ⟨y,hy,dy⟩ : ∃ y ∈ u, v y ≠ line a b y := by
    by_contra! all
    exact ne ⟨a,b,all⟩
  refine ⟨v y - line a b y,sub_ne_zero.mpr dy,?_⟩
  rintro read ⟨r,t,h⟩
  have obs : read b = t := by
    simpa [b,slope] using slope_eq (fun z => read (v z)) dx r t (h p hp) (h x hx)
  have off : read a = r := by simp [a,obs,h p hp,line]
  rw [map_sub,sub_eq_zero]
  simpa [line,obs,off] using h y hy

theorem same_graph {v w : F → V} {u s : Finset F}
    (e : graph v u = graph w s) (read : V →ₗ[F] Y)
    (h : straight (fun z => read (w z)) s) : straight (fun z => read (v z)) u := by
  obtain ⟨a,b,k⟩ := h
  refine ⟨a,b,fun z hz => ?_⟩
  have mem : (z,v z) ∈ graph w s := e ▸ (show (z,v z) ∈ graph v u from mem_image_of_mem _ hz)
  obtain ⟨x,hx,he⟩ := mem_image.mp mem
  obtain ⟨rfl,eq⟩ := Prod.mk.inj he
  simpa only [eq] using k x hx

variable (tapes : Finset T) (read : T → V →ₗ[F] Y) (budget : ℕ)

def separates := ∀ d : V, d ≠ 0 → (tapes.filter fun z => read z d = 0).card ≤ budget

theorem triples (sep : separates tapes read budget) (book : Finset (F × V)) (limit : ℕ) :
    (tapes.filter fun z => limit ≤ (remaining book (read z)).card).card * limit ≤
      book.card.choose 3 * budget := by
  apply sampling
  intro g _
  by_cases existsHit : ∃ z, survives (read z) g
  · obtain ⟨_,v,u,e,ne,_⟩ := existsHit
    obtain ⟨d,nd,all⟩ := discrepancy (Y := Y) ne
    refine (card_le_card ?_).trans (sep d nd)
    intro z hz
    obtain ⟨hz,w,s,ew,_,hs⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,all _ (same_graph (e.trans ew.symm) _ hs)⟩
  · push Not at existsHit
    simp [existsHit]

/-- Pair collisions are counted once per unordered pair. -/
def collides (obs : V →ₗ[F] Y) (p : Finset V) :=
  ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ obs x = obs y

theorem pairs (sep : separates tapes read budget) (book : Finset V) :
    (tapes.filter fun z => collides (read z) book).card ≤ book.card.choose 2 * budget := by
  have each : ∀ p ∈ book.powersetCard 2,
      (tapes.filter fun z => collides (read z) p).card ≤ budget := by
    intro p hp
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    refine (card_le_card ?_).trans (sep (x-y) (sub_ne_zero.mpr ne))
    intro z hz
    obtain ⟨hz,u,hu,v,hv,diff,eq⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz,?_⟩
    simp only [mem_insert,mem_singleton] at hu hv
    rw [map_sub,sub_eq_zero]
    grind
  have h := exceptional tapes _ (fun p z => collides (read z) p) 1 budget each
  rw [mul_one,card_powersetCard] at h
  refine (card_le_card ?_).trans h
  intro z hz
  obtain ⟨hz,x,hx,y,hy,ne,e⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz,card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨?_,?_⟩⟩⟩
  · exact mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hx,hy],by simp [ne]⟩
  · exact ⟨x,by simp,y,by simp,ne,e⟩

/-- With replacement, including repeated points and the empty batch. -/
theorem batch [Fintype T] (sep : separates univ read budget) (u : ℕ) :
    separates univ (fun z : Fin u → T => LinearMap.pi (fun i => read (z i))) (budget^u) := by
  intro d ne
  refine le_trans ?_ (Nat.pow_le_pow_left (sep d ne) u)
  rw [← Fintype.card_piFinset_const]
  apply card_le_card
  intro z hz
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨_,h⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hz
  exact mem_filter.mpr ⟨mem_univ _,congrFun h i⟩

/-- One sample tape is reused across the whole tree. Index all prefixes
before drawing the tape, including prefixes selected adaptively later. -/
theorem simultaneous {P : Type} (sep : separates tapes read budget)
    (nodes : Finset P) (parents : P → Finset V) (children : P → Finset (F × V))
    (limit : ℕ) :
    ∃ bad ⊆ tapes,
      bad.card * limit ≤ ∑ p ∈ nodes,
        ((parents p).card.choose 2 * budget * limit + (children p).card.choose 3 * budget) ∧
      ∀ z ∈ tapes, z ∉ bad → ∀ p ∈ nodes,
        ¬ collides (read z) (parents p) ∧ (remaining (children p) (read z)).card < limit := by
  let l := fun p => tapes.filter fun z => collides (read z) (parents p)
  let r := fun p => tapes.filter fun z => limit ≤ (remaining (children p) (read z)).card
  refine ⟨nodes.biUnion (fun p => l p ∪ r p),?_,?_,?_⟩
  · exact biUnion_subset.mpr (fun _ _ => union_subset (filter_subset _ _) (filter_subset _ _))
  · refine (Nat.mul_le_mul_right limit card_biUnion_le).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro p _
    refine (Nat.mul_le_mul_right limit (card_union_le _ _)).trans ?_
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right limit (pairs tapes read budget sep _))
      (triples tapes read budget sep _ _)
  · intro z hz ok p hp
    have h : z ∉ l p ∪ r p := fun e => ok (mem_biUnion.mpr ⟨p,hp,e⟩)
    simpa [l,r,hz] using h

end
end FormalProof4FHE.HasteBoots.HayateAffineFold
