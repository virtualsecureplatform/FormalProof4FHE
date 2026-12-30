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


end
end FormalProof4FHE.HasteBoots.HayateDesign
