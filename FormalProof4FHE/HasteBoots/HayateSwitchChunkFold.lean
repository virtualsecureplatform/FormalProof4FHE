module
public import FormalProof4FHE.HasteBoots.HayateSwitchChunkParallel

@[expose] public section
/-! The row-major layout identifies the result of the parallel fold
with the explicit-vector component of the mathematical residual. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Chunk
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Expansion (extend coeff)
variable {p q : Plan K}

def weights (d : ℕ) (z : Fn) : Fn :=
  fun i => if i < 2^d then coeff z d i else 0

theorem sum_eq (h : p.k = 2^q.d * q.k) (γ : Fin q.d → K) (v : p.Message) :
    sum q.k (2^q.d) (weights q.d (extend γ)) (extend v) =
      Residual.foldMap (rowMajor p q h) γ v := by
  funext j
  change sum _ _ _ _ j = collapse γ (Plan.split (rowMajor p q h) v) j
  rw [sum,← Fin.sum_univ_eq_sum_range,collapse_eq,combine,← Equiv.sum_comp (bitIndex q.d)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let t := (rowMajor p q h).symm (bitIndex q.d i,j)
  have addr : i.val*q.k+j.val = t.val := (rowMajor_address _ _ h i j).symm
  rw [weights,ite_eq_left i.isLt,Expansion.final_coeff,addr]
  change _ * (if e : t.val < p.k then v ⟨t.val,e⟩ else 0) = _
  rw [dite_eq_left t.isLt]
  rfl

theorem fold_eq (h : p.k = 2^q.d * q.k) (pos : 0 < q.k) (small : q.k < 2^64)
    (γ : Fin q.d → K) (v : p.Message) :
    parallel q.k (capture q.k (2^q.d) (weights q.d (extend γ)) (extend v)) 0 =
      some (Residual.foldMap (rowMajor p q h) γ v) := by
  rw [parallel_eq _ _ pos small,sum_eq h]

end Chunk

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
