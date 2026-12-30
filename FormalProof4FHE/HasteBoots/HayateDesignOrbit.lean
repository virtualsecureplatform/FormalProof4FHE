module
public import FormalProof4FHE.HasteBoots.HayateDesignLines
public import FormalProof4FHE.HasteBoots.HayateDesignGold
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
/-! Specialization to the cyclic projected encoder with independent trailing weights. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module
open scoped Classical
noncomputable section

open HayateOrbit HayateOrbit.Profile WhirParameters

variable {F : Type} [Field F] {K N W : ℕ}

def first (g : F) (i : Fin N) : (Fin K → F) →ₗ[F] F :=
  row Fin.val (g ^ i.val)

def tailRows (g : F) (i : Fin N) : (Fin K → F) →ₗ[F] (Fin W → F) :=
  LinearMap.pi fun u => row Fin.val (g ^ ((i.val + 1 + u.val) % N))

theorem cyclic (g : F) (a : Fin N → Fin W → F) :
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

def countOrbit (g : F) (s : Stage) (r : ℕ) :=
  incidence (first (K := s.K) (N := s.N) g) (tailRows (W := s.w-1) g) r (cap s r)

/-- For each committed stage, the higher-dimensional incidence estimate
implies a simultaneous design and list bound over the whole weight space. -/
theorem projected_design (j : Fin 6) (field : Fintype.card F = goldilocksPrime)
    {g : F} (root : IsPrimitiveRoot g (stage j).N)
    (higher : ∀ r ∈ Icc 2 (stage j).w, countOrbit g (stage j) r) :
    let s := stage j
    ∃ bad : Finset (Fin s.N → Fin (s.w-1) → F),
      bad.card * 2^268 ≤ Fintype.card (Fin s.N → Fin (s.w-1) → F) ∧
      ∀ a ∉ bad,
        let C := fun i v => projected (k := s.K) g a i v
        (∀ y, design F (agreeing C y) s.t s.w) ∧
        lists univ C s.A s.w := by
  let s := stage j
  have count : ∀ r ∈ Icc 1 s.w, countOrbit g s r := by
    intro r hr
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    by_cases h : r = 1
    · subst r
      have room : s.K ≤ Fintype.card (Fin s.N) := by
        rw [Fintype.card_fin]
        exact (params j).2.1
      simpa only [countOrbit,cap,degree,one_mul,one_pow,mul_one,field] using
        lines (first g) (tailRows (W := s.w-1) g) (params j).1 room (mds root)
    exact higher r (mem_Icc.mpr ⟨by omega,hi⟩)
  obtain ⟨bad,h,ok⟩ := gold_design j (first g) (tailRows (W := s.w-1) g)
    field (Fintype.card_fin _) count
  refine ⟨bad,h.trans (le_of_eq ?_),fun a ha => ?_⟩
  · exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
  have good := ok a ha
  rw [cyclic] at good
  exact good

end
end FormalProof4FHE.HasteBoots.HayateDesign
