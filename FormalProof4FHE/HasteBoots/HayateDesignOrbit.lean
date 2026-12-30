module
public import FormalProof4FHE.HasteBoots.HayateDesignLines
public import FormalProof4FHE.HasteBoots.HayateDesignGold
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
/-! Specialization to the cyclic projected encoder with seven independent trailing weights. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section



open HayateOrbit HayateOrbit.Profile WhirParameters

variable {F : Type} [Field F] {K N : ℕ}

def first (g : F) (i : Fin N) : (Fin K → F) →ₗ[F] F :=
  row Fin.val (g ^ i.val)

def tailRows (g : F) (i : Fin N) : (Fin K → F) →ₗ[F] (Fin 7 → F) :=
  LinearMap.pi fun u => row Fin.val (g ^ ((i.val + 1 + u.val) % N))

theorem cyclic (g : F) (a : Fin N → Fin 7 → F) :
    encode (first (K := K) g) (tailRows g) a =
      fun i v => projected g a i v := by
  funext i v
  simp [encode,symbol,first,tailRows,dotProductEquiv,dotProduct,projected,LinearMap.sum_apply]

theorem mds {g : F} (root : IsPrimitiveRoot g N) (T : Finset (Fin N)) (ht : T.card = K)
    (v : Fin K → F) (h : ∀ i ∈ T, first g i v = 0) : v = 0 := by
  let e := (T.equivFinOfCardEq ht).symm
  have inj : Function.Injective (fun j => g ^ (e j).val.val) := by
    intro i j eq
    exact e.injective (Subtype.ext (Fin.ext (root.pow_inj (e i).val.isLt (e j).val.isLt eq)))
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero inj
  intro j
  simpa only [first,row_apply] using h (e j).val (e j).property

variable [Fintype F]

def countOrbit (g : F) (b : Bool) (r : ℕ) :=
  incidence (first (K := k b) (N := n b) g) (tailRows g) r (cap b r)

theorem projected_design (b : Bool) (field : Fintype.card F = goldilocksPrime)
    {g : F} (root : IsPrimitiveRoot g (n b))
    (higher : ∀ r ∈ Icc 2 8, countOrbit g b r) :
    ∃ bad : Finset (Fin (n b) → Fin 7 → F),
      bad.card * 2^268 ≤ Fintype.card (Fin (n b) → Fin 7 → F) ∧
      ∀ a ∉ bad,
        let C := fun i v => projected (k := k b) g a i v
        (∀ y, design F (agreeing C y) (threshold b) 8) ∧
        lists univ C (agreement b) 8 := by
  have count : ∀ r ∈ Icc 1 8, countOrbit g b r := by
    intro r hr
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    by_cases h : r = 1
    · subst r
      have pos : 0 < k b := by cases b <;> decide
      have room : k b ≤ Fintype.card (Fin (n b)) := by rw [Fintype.card_fin,n]; omega
      simpa only [countOrbit,cap,degree,one_mul,one_pow,mul_one,field] using
        lines (first g) (tailRows g) pos room (mds root)
    exact higher r (mem_Icc.mpr ⟨by omega,hi⟩)
  obtain ⟨bad,h,ok⟩ := gold_design b (first g) (tailRows g) field (Fintype.card_fin _) count
  refine ⟨bad,h.trans (le_of_eq ?_),fun a ha => ?_⟩
  · congr 1
    apply Subsingleton.elim
  have good := ok a ha
  rw [cyclic] at good
  exact good

end
end FormalProof4FHE.HasteBoots.HayateDesign
