module
public import FormalProof4FHE.HasteBoots.HayateSwitchBatch
public import FormalProof4FHE.HasteBoots.HayateSwitchDescent

@[expose] public section
/-! Combine the prior claim, sample replies and distinct authenticated positions. Count the original draws with replacement. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J : Type} [Field E] [Fintype J] {m t d : ℕ}
variable (C : I → (J → E) →ₗ[E] E) (e : J → Bits m) (z : Tape m t E)
    (y : I → E) (r : Fin t → E) (w : J → E) (v : E)

abbrev Terms (t : ℕ) (S : Finset I) := Option (Fin t ⊕ ↥S)

def claims (S : Finset I) : Terms t S → Eqn J E
  | none => ⟨w,v⟩
  | some (.inl j) => ⟨represent (point e (z j)), r j⟩
  | some (.inr i) => ⟨represent (C i.val),y i.val⟩

def Satisfies (S : Finset I) (a : J → E) :=
  ∀ u, (claims C e z y r w v S u).holds a

theorem satisfies_iff (S : Finset I) (a : J → E) :
    Satisfies C e z y r w v S a ↔
      dot w a = v ∧ (∀ j, point e (z j) a = r j) ∧ ∀ i ∈ S, C i a = y i := by
  constructor
  · intro h
    refine ⟨h none,fun j => ?_,fun i hi => ?_⟩
    · simpa only [claims,Eqn.holds,represent_eq] using h (some (.inl j))
    · simpa only [claims,Eqn.holds,represent_eq] using h (some (.inr ⟨i,hi⟩))
  · rintro ⟨hw,hr,hy⟩ (_|j|i)
    · exact hw
    · simpa only [claims,Eqn.holds,represent_eq] using hr j
    · simpa only [claims,Eqn.holds,represent_eq] using hy i.val i.property

def picks (ids : Fin d → I) := univ.image ids

theorem draws_iff (ids : Fin d → I) (P : I → Prop) :
    (∀ i ∈ picks ids, P i) ↔ ∀ j, P (ids j) := by
  constructor
  · exact fun h j => h _ (mem_image_of_mem _ (mem_univ _))
  · intro h i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j

theorem draw_count (good : Finset I) (D : Finset (Fin d → I))
    (onlyGood : ∀ ids ∈ D, ∀ j, ids j ∈ good) :
    D.card ≤ good.card ^ d := by
  rw [← Fintype.card_piFinset_const]
  exact card_le_card fun ids h => Fintype.mem_piFinset.mpr (onlyGood ids h)

theorem query_error [Fintype I] {A : ℕ} (a : J → E)
    (D : Finset (Fin d → I))
    (pass : ∀ ids ∈ D, Satisfies C e z y r w v (picks ids) a)
    (wrong : ¬Leaf C A e z y r w v) : D.card ≤ (A-1)^d := by
  rcases D.eq_empty_or_nonempty with h|⟨ids,h⟩
  · simp [h]
  have valid := fun x hx => (satisfies_iff C e z y r w v (picks x) a).mp (pass x hx)
  let good := univ.filter fun i => C i a = y i
  have low : good.card < A := lt_of_not_ge fun many =>
    wrong ⟨a,many,(valid ids h).2.1,(valid ids h).1⟩
  refine le_trans (draw_count good D ?_) (Nat.pow_le_pow_left (by omega) d)
  intro x hx j
  exact mem_filter.mpr ⟨mem_univ _,(draws_iff x _).mp (valid x hx).2.2 j⟩


end
end FormalProof4FHE.HasteBoots.HayateSwitch
