module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifTop

@[expose] public section
/-! Link the extracted WHIR entry to the verifier's bit-reversed
rows. Only indices below the supplied coefficient length contribute
to each evaluation. All six live stages lie in the proved domain. -/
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
open Finset

namespace Dif
variable {k d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)
open Buffers


def Supported (k n : ℕ) (w : F) :=
  ∃ d : ℕ, 11 ≤ d ∧ d ≤ 20 ∧ 4*k ≤ 2^d ∧ n = 2^d ∧ w = generator d

theorem stage_supported (i : Fin 6) :
    Supported (stage i).K (stage i).N (liveRoots i) := by
  refine ⟨(stage i).N.log2,?_,?_,?_,?_,(stage_root i).symm⟩ <;>
    fin_cases i <;> decide +kernel

variable {w : F}

def coeffs (m : Fin k → F) : Row := fun i => if h : i < k then m ⟨i,h⟩ else 0

theorem padded_coeffs (m : Fin k → F) : Top.padded k (coeffs m) = coeffs m := by
  funext i
  by_cases h : i < k <;> simp [Top.padded,patch,Base.zeros,coeffs,h]

theorem evaluate (m : Fin k → F) (le : k ≤ 2^d) (x : F) :
    evaluation d (coeffs m) x = row Fin.val x m := by
  rw [evaluation,row_apply]
  calc
    _ = ∑ i ∈ range k, x^i * coeffs m i := by
      symm
      apply Finset.sum_subset (Finset.range_mono le)
      intro i _ out
      rw [coeffs,dite_eq_right (mt mem_range.mpr out),mul_zero]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [coeffs,dite_eq_left i.isLt]

theorem bit_order (m : Fin k → F) (lo : 11 ≤ d) (hi : d ≤ 20) (le : k ≤ 2^d)
    (i : Fin (2^d)) :
    dif d (generator d) (Top.padded k (coeffs m)) i.val =
      Orbit.permutation m (2^d) (generator d) i := by
  have h : 0 < d → generator d ^ (2^(d-1) : ℕ) = -1 := by
    intro p
    have root := primitive (d := d-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel p] at root
    apply NTTButterfly.half_power
    rwa [Nat.sub_add_cancel p]
  rw [HayateKeyTransform.transform _ _ _ _ (by omega) i.isLt h,padded_coeffs,evaluate m le,
    Orbit.permutation,Nat.log2_two_pow]

theorem returned (m : Fin k → F) (h : Supported k n w) :
    ∃ z, Top.run Top.staged n k w (coeffs m) = some (slice 0 n,z) ∧
      ∀ i : Fin n, z i.val = Orbit.permutation m n w i := by
  obtain ⟨d,lo,hi,rate,rfl,rfl⟩ := h
  obtain ⟨z,e,t⟩ := Top.run_eq lo hi rate (coeffs m)
  exact ⟨z,e,fun i => (t _ i.isLt).trans (bit_order m lo hi (by omega) i)⟩

def transform (m : Fin k → F) (n : ℕ) (w : F) : Option (Fin n → F) := do
  let (.custom (.slice 0 count),z) ← Top.run Top.staged n k w (coeffs m) | none
  if count = n then some (fun i => z i.val) else none

theorem transform_eq (m : Fin k → F) (h : Supported k n w) :
    transform m n w = some (Orbit.permutation m n w) := by
  obtain ⟨z,e,ok⟩ := returned m h
  rw [transform,e]
  change (if n = n then some (fun i : Fin n => z i.val) else none) = _
  rw [ite_eq_left rfl,funext ok]

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
