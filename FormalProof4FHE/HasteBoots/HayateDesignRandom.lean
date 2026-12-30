module
public import FormalProof4FHE.HasteBoots.HayateDesignPatterns

@[expose] public section
/-! From the exponential moment of window losses to random list decoding. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section

variable {F V J I : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype V] [Fintype J] [Fintype I]


variable (p : I → V →ₗ[F] F) (L : I → V →ₗ[F] (J → F))

def active (U : Submodule F V) (w t : ℕ) :=
  (patterns (I := I) U w).filter fun W =>
    (∀ i, W i ≤ U) ∧ finrank F U * t ≤ ∑ i, finrank F (W i)

def failures (U : Submodule F V) (w t : ℕ) :=
  (active (I := I) U w t).biUnion (accepts p L)

local instance : Fintype (Submodule F V) :=
  Fintype.ofInjective (fun U => (U : Set V)) SetLike.coe_injective

def spaces (F V : Type) [Field F] [AddCommGroup V] [Module F V] [Fintype V] (r : ℕ) :=
  univ.filter fun U : Submodule F V => finrank F U = r

def moment (r : ℕ) :=
  ∑ U ∈ spaces F V r, Fintype.card F ^ totalLoss p L U

def exceptional (w t r : ℕ) :=
  (spaces F V r).biUnion fun U => failures p L U w t

theorem per_rank (w t r : ℕ) :
    (exceptional p L w t r).card * Fintype.card F ^ (r*t) ≤
      Fintype.card (I → J → F) *
        (cost (Fintype.card F) (Fintype.card I) w r * moment p L r) := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul,moment,mul_sum,mul_sum]
  refine sum_le_sum fun U hU => ?_
  rw [← (mem_filter.mp hU).2]
  unfold failures
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul,mul_left_comm]
  refine (sum_le_card_nsmul _ _ _ (fun W hW =>
    independent p L (mem_filter.mp hW).2.1 (mem_filter.mp hW).2.2)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans (count_patterns U w))

def encode (a : I → J → F) (i : I) (v : V) := symbol (p i) (L i) (a i) v

theorem outside {w t : ℕ} {a : I → J → F}
    (ha : a ∉ (Icc 1 w).biUnion (exceptional p L w t)) (y : I → F) :
    design F (agreeing (encode p L a) y) t w := by
  intro s large small
  by_contra! many
  apply ha
  have pos := positive F large
  have lt := dim_lt F s (card_pos.mp (by omega))
  let h := agreeing (encode p L a) y
  refine mem_biUnion.mpr ⟨dim F s,mem_Icc.mpr ⟨pos,by omega⟩,
    mem_biUnion.mpr ⟨dir F s,mem_filter.mpr ⟨mem_univ _,rfl⟩,
    mem_biUnion.mpr ⟨fun i => dir F (s ∩ h i),mem_filter.mpr
      ⟨covered s large small h,fun i => mono F inter_subset_left,many⟩,?_⟩⟩⟩
  apply (accepts_iff ..).mpr
  intro i
  apply (dir_le F).mpr
  intro x hx z hz
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact ((mem_filter.mp (mem_inter.mp hx).2).2).trans
    ((mem_filter.mp (mem_inter.mp hz).2).2).symm

theorem randomized {w t A B : ℕ} (pos : 0 < w)
    (amount : Fintype.card I + w*t ≤ (w+1)*A)
    (budget : ∀ r ∈ Icc 1 w,
      cost (Fintype.card F) (Fintype.card I) w r * moment p L r * (w * B) ≤
        Fintype.card F ^ (r*t)) :
    ∃ bad : Finset (I → J → F), bad.card * B ≤ Fintype.card (I → J → F) ∧
      ∀ a ∉ bad, (∀ y, design F (agreeing (encode p L a) y) t w) ∧
        HayateOrbit.lists univ (encode p L a) A w := by
  refine ⟨(Icc 1 w).biUnion (exceptional p L w t),?_,fun a ha =>
    ⟨outside p L ha,decoding F _ pos amount (outside p L ha)⟩⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc,mul_comm B]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ (Fintype.card (I → J → F)) ?_).trans
    (by simp [mul_comm])
  intro r hr
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := F)) (r*t))
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ (per_rank p L w t r)).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (budget r hr)

end
end FormalProof4FHE.HasteBoots.HayateDesign
