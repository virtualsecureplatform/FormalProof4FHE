module
public import FormalProof4FHE.HasteBoots.HayateDesignOrbit
public import FormalProof4FHE.HasteBoots.HayateDesignSampling

@[expose] public section
/-! One exceptional set for the product of all six independent stage setups. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section



theorem joint {I : Type} [Fintype I] [DecidableEq I] (T : I → Type) [∀ i, Fintype (T i)]
    (P : ∀ i, T i → Prop) (B : ℕ)
    (bound : ∀ i, ∃ bad : Finset (T i), bad.card * B ≤ Fintype.card (T i) ∧
      ∀ a ∉ bad, P i a) :
    ∃ bad : Finset (∀ i, T i), bad.card * B ≤ Fintype.card I * Fintype.card (∀ i, T i) ∧
      ∀ a ∉ bad, ∀ i, P i (a i) := by
  choose bad small good using bound
  let fail := fun i => univ.filter fun a : ∀ j, T j => a i ∈ bad i
  have one (i : I) : (fail i).card * B ≤ Fintype.card (∀ j, T j) := by
    let e := Equiv.piSplitAt i T
    have size := card_le_card (show (fail i).map e.toEmbedding ⊆ bad i ×ˢ univ by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩)
    rw [card_map,card_product,card_univ] at size
    refine (Nat.mul_le_mul_right _ size).trans ?_
    rw [Fintype.card_congr e,Fintype.card_prod,mul_right_comm]
    exact Nat.mul_le_mul_right _ (small i)
  refine ⟨univ.biUnion fail,?_,fun a ha i => good i _ (fun h =>
    ha (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩))⟩
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul,← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => one i

open HayateOrbit WhirParameters

abbrev Weights (F : Type) (i : Fin 6) :=
  Fin (stage i).N → Fin ((stage i).w - 1) → F

theorem all_stages {F : Type} [Field F] [Fintype F]
    (field : Fintype.card F = goldilocksPrime) (g : Fin 6 → F)
    (roots : ∀ i, IsPrimitiveRoot (g i) (stage i).N)
    (higher : ∀ i, ∀ r ∈ Icc 2 (stage i).w, countOrbit (g i) (stage i) r) :
    ∃ bad : Finset (∀ i, Weights F i),
      bad.card * 2^268 ≤ 6 * Fintype.card (∀ i, Weights F i) ∧
      ∀ a ∉ bad, ∀ i,
        let s := stage i
        let C := fun j v => projected (k := s.K) (g i) (a i) j v
        (∀ y, design F (agreeing C y) s.t s.w) ∧ lists univ C s.A s.w := by
  exact joint (Weights F) (fun i a =>
    let s := stage i
    let C := fun j v => projected (k := s.K) (g i) a j v
    (∀ y, design F (agreeing C y) s.t s.w) ∧ lists univ C s.A s.w)
    _ (fun i => projected_design i field (roots i) (higher i))

end
end FormalProof4FHE.HasteBoots.HayateDesign
