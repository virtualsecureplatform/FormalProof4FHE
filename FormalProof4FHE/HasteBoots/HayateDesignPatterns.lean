module
public import FormalProof4FHE.HasteBoots.HayateDesignExcess
public import FormalProof4FHE.HasteBoots.HayateDesignWindow

@[expose] public section
/-! Counting simultaneous constraints without enumerating received words. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section

variable {F V J I : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype V] [Fintype J] [Fintype I]


omit [Fintype F] [Fintype V] in
theorem dim_lt (F : Type) [Field F] [Module F V] [FiniteDimensional F V]
    (s : Finset V) (hs : s.Nonempty) : dim F s < s.card := by
  by_cases h : 1 < s.card
  · obtain ⟨u,hu,hne,eq,_⟩ := split F h
    rw [eq]
    exact Nat.lt_of_le_of_lt (dim_lt F u hne) (card_lt_card hu)
  · rw [zero_dim F (by omega)]
    exact card_pos.mpr hs
termination_by s.card
decreasing_by exact card_lt_card hu

omit [FiniteDimensional F V] [Fintype V] [Fintype F] in
theorem translate_dir (F : Type) [Field F] [Module F V] (s : Finset V) (a : V) :
    dir F (s.image (· - a)) = dir F s := by
  apply le_antisymm
  · apply (dir_le F).mpr
    intro x hx y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    simpa using difference F hb hc
  · apply (dir_le F).mpr
    intro x hx y hy
    simpa using difference F (mem_image_of_mem (fun b => b - a) hx)
      (mem_image_of_mem (fun b => b - a) hy)

def patterns (U : Submodule F V) (w : ℕ) : Finset (I → Submodule F V) :=
  if finrank F U = 1 then
    (univ : Finset (I → Bool)).image fun b i => if b i then U else ⊥
  else
    (univ : Finset (Fin (w+1) → U)).biUnion fun v =>
      let s := univ.image fun j => (v j).val
      (Fintype.piFinset fun _ : I => s.powerset).image fun h i => dir F (h i)

def cost (q n w r : ℕ) :=
  if r = 1 then 2^n else (q^r)^(w+1) * (2^(w+1))^n

omit [FiniteDimensional F V] in
theorem count_patterns (U : Submodule F V) (w : ℕ) :
    (patterns (I := I) U w).card ≤ cost (Fintype.card F) (Fintype.card I) w (finrank F U) := by
  unfold patterns cost
  split
  · exact card_image_le.trans (by simp)
  · refine card_biUnion_le.trans ?_
    have eq : Fintype.card (Fin (w+1) → U) = (Fintype.card F ^ finrank F U) ^ (w+1) := by
      rw [Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K := F)]
    rw [← eq,← card_univ,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun v _ => card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    simp only [card_powerset,prod_const]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
      (card_image_le.trans (by simp))) _

omit [Fintype F] in
theorem covered (s : Finset V) (large : 1 < s.card) {w : ℕ} (small : s.card ≤ w+1)
    (h : I → Finset V) :
    (fun i => dir F (s ∩ h i)) ∈ patterns (dir F s) w := by
  let U := dir F s
  unfold patterns
  split
  next one =>
    refine mem_image.mpr ⟨fun i => decide (dir F (s ∩ h i) = U),mem_univ _,?_⟩
    funext i
    simp only [decide_eq_true_eq]
    split
    · exact Eq.symm (by assumption)
    next ne =>
      refine Submodule.eq_of_le_of_finrank_le bot_le ?_
      rw [finrank_bot]
      by_contra! pos
      exact ne (Submodule.eq_of_le_of_finrank_le (mono F inter_subset_left)
        (one.le.trans pos))
  next =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥s ≤ Fintype.card (Fin (w+1)) by simpa)
    let f : ↥s → U := fun b => ⟨_,difference F b.property ha⟩
    let v := Function.extend e f (fun _ => (0 : U))
    refine mem_biUnion.mpr ⟨v,mem_univ _,mem_image.mpr
      ⟨fun i => (s ∩ h i).image (· - a),?_,funext fun i => translate_dir F _ a⟩⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨e ⟨b,(mem_inter.mp hb).1⟩,mem_univ _,?_⟩
    simp [v,e.injective.extend_apply,f]

end
end FormalProof4FHE.HasteBoots.HayateDesign
