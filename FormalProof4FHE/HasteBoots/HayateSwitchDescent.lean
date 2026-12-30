module
public import FormalProof4FHE.HasteBoots.HayateSwitchClean
public import FormalProof4FHE.HasteBoots.HayateSwitchExtension

@[expose] public section
/-! Any extension candidate agreeing with a base-field oracle on enough columns descends to the base field. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {F V W I : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {A L : ℕ}

theorem list_distance {cols : Finset I} {C : I → V →ₗ[F] W}
    (size : lists cols (fun i => C i) A L) (small : L < Fintype.card F)
    {v w : V} (s : Finset I) (inside : s ⊆ cols) (many : A ≤ s.card)
    (agrees : ∀ i ∈ s, C i v = C i w) : v = w := by
  by_contra h
  let f (x : F) := x • (v-w)
  have inj : Function.Injective f := fun x y eq =>
    sub_eq_zero.mp ((smul_eq_zero.mp
      (show (x-y) • (v-w) = 0 by rw [sub_smul]; exact sub_eq_zero.mpr eq)).resolve_right
        (sub_ne_zero.mpr h))
  have bound := size (fun _ => 0) (univ.image f) (by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    refine many.trans (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨inside hi,by simp [f,agrees i hi]⟩)
  rw [card_image_of_injective _ inj,card_univ] at bound
  exact small.not_ge bound

variable {B E : Type} [Field B] [Field E] [Algebra B E]
    {k n w d : ℕ} {g : B} {a : Fin n → Fin w → B}

def embed (E : Type) [Field E] [Algebra B E] (y : Table I d B) : Table I d E :=
  fun i r => algebraMap B E (y i r)

theorem bundle_base (v : Table (Fin k) d B) (i : Fin n) :
    bundle (lifted g a) i (embed E v) =
      embed E (fun j => bundle (projected g a) j v) i := by
  funext r
  exact lifted_base g a i (fun j => v j r)

theorem parent_of_agreements {J : Type} [Fintype I] [Fintype J] [Fintype B]
    {C : I → (J → B) →ₗ[B] B} {u : Table J d B} {y : Table I d B}
    (s : Finset I) (many : A ≤ s.card)
    (matchesAt : ∀ i ∈ s, bundle C i u = y i) : u ∈ parents C A y := by
  refine mem_filter.mpr ⟨mem_univ _,many.trans (card_le_card ?_)⟩
  intro i hi
  exact (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨mem_univ _,matchesAt i hi⟩

theorem descend [Fintype B] [Fintype E] (π : E →ₗ[B] B) (one : π 1 = 1)
    (size : lists univ (fun i => bundle (R := Bits d) (lifted (k := k) (E := E) g a) i) A L)
    (small : L < Fintype.card E) (y : Table (Fin n) d B)
    {v : Table (Fin k) d E} (h : v ∈ parents (lifted g a) A (embed E y)) :
    ∃ b : Table (Fin k) d B, v = embed E b ∧ b ∈ parents (projected g a) A y := by
  let b := fun j r => π (v j r)
  let S := @filter _ (fun i => bundle (lifted g a) i v = embed E y i)
    (fun _ => Classical.propDecidable _) univ
  have many : A ≤ S.card := (mem_filter.mp h).2
  have matchB (i) (hi : i ∈ S) : bundle (projected g a) i b = y i := by
    funext r
    have hi' := (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hi
    change projected g a i (fun j => π (v j r)) = y i r
    rw [← lifted_coord g a i π (fun j => v j r)]
    change π (bundle (lifted g a) i v r) = y i r
    rw [hi'.2]
    change π (algebraMap B E (y i r)) = y i r
    rw [Algebra.algebraMap_eq_smul_one,map_smul,one,smul_eq_mul,mul_one]
  refine ⟨b,list_distance (C := bundle (lifted g a)) size small S (subset_univ _) many ?_,?_⟩
  · intro i hi
    rw [bundle_base,((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hi).2]
    funext r
    simp only [embed,matchB i hi]
  exact parent_of_agreements S many matchB

end
end FormalProof4FHE.HasteBoots.HayateSwitch
