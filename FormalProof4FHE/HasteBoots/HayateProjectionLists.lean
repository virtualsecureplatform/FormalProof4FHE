module
public import FormalProof4FHE.HasteBoots.HayateProjectionBatch
public import FormalProof4FHE.HasteBoots.WhirAgreement

@[expose] public section
/-!
# Interleaved list sizes and pre-sampling books

Project nine distinct messages simultaneously to distinct base messages.
This version uses ordered pairs, so the field-size requirement is slightly
stronger than in Guruswami and Zheng, Lemma A.2.
-/
namespace FormalProof4FHE.HasteBoots.HayateOrbit
open Finset HayateAffineFold
open scoped Classical
noncomputable section

variable {B M V W I J : Type} [Field B] [Fintype B] [AddCommGroup M] [Module B M]
    [Fintype J]

def lists (cols : Finset I) (enc : I → V → W) (A L : ℕ) :=
  ∀ (y : I → W) (s : Finset V),
    (∀ v ∈ s, A ≤ (cols.filter fun i => enc i v = y i).card) → s.card ≤ L

theorem interleave {cols : Finset I} {A L : ℕ}
    {base : I → M → B} (scalar : lists cols base A L)
    (room : (L+1)*(L+1) ≤ Fintype.card B)
    (enc : I → V → W)
    (project : V → (J → B) →ₗ[B] M) (inj : Function.Injective project)
    (symbol : (J → B) → W → B)
    (commutes : ∀ v x i, base i (project v x) = symbol x (enc i v)) :
    lists cols enc A L := by
  intro y s hits
  by_contra! big
  obtain ⟨u,sub,card⟩ := exists_subset_card_eq (show L+1 ≤ s.card from big)
  let pairs := (u ×ˢ u).filter fun a => a.1 ≠ a.2
  have size : pairs.card ≤ Fintype.card B :=
    (card_filter_le _ _).trans (by rw [card_product,card]; exact room)
  obtain ⟨x,h⟩ := WhirAgreement.avoid pairs size
    (fun a => project a.1 - project a.2) (fun _ => ⊥) (by
      rintro ⟨a,b⟩ ha
      have ne := inj.ne (mem_filter.mp ha).2
      obtain ⟨z,hz⟩ := DFunLike.ne_iff.mp ne
      exact ⟨z,by simpa using sub_ne_zero.mpr hz⟩)
  have one : Set.InjOn (fun v => project v x) ↑u := by
    intro a ha b hb eq
    by_contra d
    exact h (a,b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,d⟩)
      (by simpa using sub_eq_zero.mpr eq)
  have small := scalar (fun i => symbol x (y i)) (u.image fun v => project v x) (by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    refine (hits v (sub hv)).trans (card_le_card ?_)
    intro i hi
    obtain ⟨mem,eq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem,by rw [commutes,eq]⟩)
  rw [card_image_of_injOn one,card] at small
  omega

/-- Project a simultaneous bundle by arbitrary linear combinations of rows. -/
def mix (v : J → M) : (J → B) →ₗ[B] M :=
  ∑ j, (LinearMap.proj j).smulRight (v j)

omit [Fintype B] in
theorem mix_apply (v : J → M) (x : J → B) :
    mix v x = ∑ j, x j • v j := by
  simp [mix,LinearMap.sum_apply]

theorem rows {cols : Finset I} {A L : ℕ} (base : I → M →ₗ[B] B)
    (scalar : lists cols (fun i => base i) A L)
    (room : (L+1)*(L+1) ≤ Fintype.card B) :
    lists cols (fun i (v : J → M) j => base i (v j)) A L := by
  refine interleave scalar room _ mix ?_ (fun x y => ∑ j, x j * y j) ?_
  · intro a b eq
    funext j
    have h := DFunLike.congr_fun eq (fun i => if i = j then (1:B) else 0)
    simpa [mix_apply,ite_smul] using h
  · intro v x i
    simp [mix_apply]

variable {F : Type} [Field F] [Fintype F] [Fintype V] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

def near (cols : Finset I) (C : I → V →ₗ[F] W) (A : ℕ) (y : I → W) :=
  univ.filter (fun v => A ≤ (cols.filter fun i => C i v = y i).card)

omit [Fintype F] in
theorem near_size {cols : Finset I} {C : I → V →ₗ[F] W} {A L : ℕ}
    (h : lists cols (fun i => C i) A L) (y : I → W) :
    (near cols C A y).card ≤ L :=
  h y _ fun _ hv => (mem_filter.mp hv).2

def book (cols : Finset I) (C : I → V →ₗ[F] W) (A : ℕ) (f g : I → W) :=
  univ.biUnion fun z : F =>
    (near cols C A (fun i => line (f i) (g i) z)).image (Prod.mk z)

theorem complete (cols : Finset I) (C : I → V →ₗ[F] W) (A : ℕ) (f g : I → W) :
    covers cols C f g A (book cols C A f g) :=
  fun z v hv => mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩⟩

theorem book_size {cols : Finset I} {C : I → V →ₗ[F] W} {A L : ℕ}
    (h : lists cols (fun i => C i) A L) (f g : I → W) :
    (book cols C A f g).card ≤ L * Fintype.card F := by
  unfold book
  refine card_biUnion_le.trans ?_
  rw [mul_comm,← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => card_image_le.trans (near_size h _)

namespace Profile

/-- Instantiate the simultaneous bound from a decoding-list hypothesis.
The per-node received words are fixed before the shared batch is drawn.
The OOD replies at each node remain universally quantified. -/
theorem from_lists {P R : Type} [Fintype I] [Fintype (I → R → F)] (large : Bool)
    (order : Fintype.card F = q) (index : I → Fin (m large) → Bool)
    (inj : Function.Injective index)
    (nodes branch : Finset P) (size : nodes.card ≤ prefixes) (active : branch.card ≤ internal)
    (C : Fin (n large) → (I → R → F) →ₗ[F] W)
    (list : lists univ (fun i => C i) (agreement large) 8)
    (y f g : P → Fin (n large) → W) :
    ∃ bad : Finset (Tape large F),
      bad.card * 2^268 ≤ Fintype.card (Tape large F) ∧
      ∀ z ∉ bad, ∀ p ∈ nodes,
        let read := reader (R := R) large index z
        let s := near univ C (agreement large) (y p)
        (∀ a ∈ s, ∀ b ∈ s, read a = read b → a = b) ∧
        (p ∈ branch → ∀ r t,
          (¬ ∃ a b, joint univ C read (f p) (g p) r t (agreement large) a b) →
          (@Finset.filter _ (fun x => ∃ v,
            candidate univ C read (f p) (g p) r t (agreement large) x v) (fun _ => Classical.propDecidable _) univ).card ≤
              n large - agreement large + 1) := by
  let children := fun p => if p ∈ branch then book univ C (agreement large) (f p) (g p) else ∅
  have count : (nodes.filter fun p => children p ≠ ∅).card ≤ internal := by
    apply le_trans _ active
    apply card_le_card
    intro p hp
    by_contra miss
    exact (mem_filter.mp hp).2 (by simp [children,miss])
  have card (p) : (children p).card ≤ 8*q := by
    unfold children
    split
    · simpa only [order] using book_size (C := C) list (f p) (g p)
    · simp
  obtain ⟨bad,bound,ok⟩ := adaptive (W := W) large order index inj nodes
    (fun p => near univ C (agreement large) (y p)) children size count
    (fun p _ => ⟨near_size (C := C) list _,card p⟩)
  refine ⟨bad,bound,fun z hz p hp => ⟨(ok z hz p hp).1,fun br => ?_⟩⟩
  exact (ok z hz p hp).2 C (f p) (g p) (by
    simpa only [children,ite_eq_left br] using complete univ C (agreement large) (f p) (g p))

end Profile

end
end FormalProof4FHE.HasteBoots.HayateOrbit
