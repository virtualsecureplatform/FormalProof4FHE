module
public import FormalProof4FHE.HasteBoots.HayateFoldTriples

@[expose] public section
/-!
# One-batch sampling and adaptive fold replies

A book lists possible messages before the sample is drawn. Each bad
triple is charged once, regardless of the OOD reply chosen afterwards.
All bounds use cardinalities so they also apply to finite sample tapes.
-/
namespace FormalProof4FHE.HasteBoots.HayateAffineFold
open Finset
open scoped Classical
noncomputable section

variable {F V W Y I T : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y]

def graph (v : F → V) (u : Finset F) := u.image (fun z => (z,v z))

def survives (read : V →ₗ[F] Y) (g : Finset (F × V)) : Prop :=
  ∃ (v : F → V) (u : Finset F), graph v u = g ∧ ¬ straight v u ∧
    straight (fun z => read (v z)) u

def remaining (book : Finset (F × V)) (read : V →ₗ[F] Y) :=
  (book.powersetCard 3).filter (survives read)

theorem charge (book : Finset (F × V)) (read : V →ₗ[F] Y)
    (s : Finset F) (v : F → V) (listed : ∀ z ∈ s, (z,v z) ∈ book)
    (reply : straight (fun z => read (v z)) s) :
    (bent v s).card ≤ (remaining book read).card := by
  have inj : Function.Injective (graph v) := by
    have left : Function.LeftInverse (fun g : Finset (F × V) => g.image Prod.fst) (graph v) :=
      fun u => by simp [graph,image_image,Function.comp_def]
    exact left.injective
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  intro g hg
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
  obtain ⟨sub,sz,ne⟩ := mem_filter.mp hu
  have us := mem_powerset.mp sub
  obtain ⟨r,t,h⟩ := reply
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,v,u,rfl,ne,r,t,fun z hz => h z (us hz)⟩
  · exact image_subset_iff.mpr (fun z hz => listed z (us hz))
  · exact (card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)).trans sz

variable (cols : Finset I) (C : I → V →ₗ[F] W) (f g : I → W) (A : ℕ)

def covers (book : Finset (F × V)) : Prop :=
  ∀ z v, A ≤ (cols.filter fun i => C i v = line (f i) (g i) z).card → (z,v) ∈ book

/-- With no parent witness at most M = n - A + 1 challenges admit a
child. The challenge set may pick a different candidate at every point. -/
theorem preserve {book : Finset (F × V)} (listed : covers cols C f g A book)
    (cap : A ≤ cols.card) (read : V →ₗ[F] Y)
    (few : (remaining book read).card < (cols.card - A + 1).choose 2)
    (r t : Y) (none : ¬ ∃ a b, joint cols C read f g r t A a b)
    (s : Finset F) (child : ∀ z ∈ s, ∃ v, candidate cols C read f g r t A z v) :
    s.card ≤ cols.card - A + 1 := by
  by_contra! big
  have sel : ∀ z, ∃ v, z ∈ s → candidate cols C read f g r t A z v := by
    intro z
    by_cases hz : z ∈ s
    · exact (child z hz).imp (fun _ h _ => h)
    · exact ⟨0,by simp [hz]⟩
  choose v hv using sel
  have bound := charge book read s v (fun z hz => listed z _ (hv z hz).2)
    ⟨r,t,fun z hz => (hv z hz).1⟩
  by_cases line : straight v s
  · obtain ⟨a,b,h⟩ := line
    exact none ⟨a,b,backward cols C read f g r t A cap s (by omega) a b
      (fun z hz => h z hz ▸ hv z hz)⟩
  · have mono : (cols.card - A + 1).choose 2 ≤ (s.card - 1).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    exact (not_lt.mpr (mono.trans ((count line).trans bound))) few

/-- Double counting, with an explicit threshold for Markov's inequality. -/
theorem exceptional {B : Type} (tapes : Finset T) (events : Finset B)
    (fires : B → T → Prop) (limit budget : ℕ)
    (each : ∀ b ∈ events, (tapes.filter (fires b)).card ≤ budget) :
    (tapes.filter fun z => limit ≤ (events.filter fun b => fires b z).card).card * limit ≤
      events.card * budget := by
  let bad := tapes.filter fun z => limit ≤ (events.filter fun b => fires b z).card
  calc
    _ ≤ ∑ z ∈ bad, (events.filter fun b => fires b z).card := by
      simpa [bad] using (sum_le_sum (s := bad) (f := fun _ => limit)
        (g := fun z => (events.filter fun b => fires b z).card) (fun z hz => (mem_filter.mp hz).2))
    _ ≤ ∑ z ∈ tapes, (events.filter fun b => fires b z).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := by
      refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := events) (t := tapes) fires).ge.trans ?_
      simpa [bipartiteAbove] using sum_le_sum each

theorem sampling (tapes : Finset T) (book : Finset (F × V)) (read : T → V →ₗ[F] Y)
    (limit budget : ℕ) (each : ∀ u ∈ book.powersetCard 3,
      (tapes.filter fun z => survives (read z) u).card ≤ budget) :
    (tapes.filter fun z => limit ≤ (remaining book (read z)).card).card * limit ≤
      book.card.choose 3 * budget := by
  rw [← card_powersetCard]
  exact exceptional tapes (book.powersetCard 3) (fun u z => survives (read z) u)
    limit budget each

end
end FormalProof4FHE.HasteBoots.HayateAffineFold
