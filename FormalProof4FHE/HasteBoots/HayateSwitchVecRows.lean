module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecBinding

@[expose] public section
/-! Canonical row-major representatives for extracted messages.
The two inverse equations distinguish equality in the field from
equality of the original raw limbs. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}
open NativeFields (goldilocksModulus)
open WhirMultiProof (baseValue)
variable {i : Fin 6}


def normalized (msg : List Raw) := ∀ x ∈ msg, x.val < goldilocksModulus

def rows (u : BaseTable i) :=
  List.ofFn fun k : Fin (2^depth i * (stage i).K) =>
    let j := finProdFinEquiv.symm k
    gold (u j.2 (bitIndex _ j.1))

theorem rows_size (u : BaseTable i) :
    (rows u).length = 2^depth i * (stage i).K := List.length_ofFn

theorem rows_normalized (u : BaseTable i) : normalized (rows u) := by
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact (u (finProdFinEquiv.symm j).2 (bitIndex _ (finProdFinEquiv.symm j).1)).val_lt

theorem rows_index (u : BaseTable i) (r : Fin (2^depth i)) (j : Fin (stage i).K) :
    (rows u)[r.val*(stage i).K + j.val]? = some (gold (u j (bitIndex _ r))) := by
  have eq : r.val * (stage i).K + j.val = (finProdFinEquiv (r,j)).val := by
    simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [eq,List.getElem?_eq_getElem (by rw [rows_size]; exact (finProdFinEquiv (r,j)).isLt)]
  simp only [rows,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

theorem source_rows (u : BaseTable i) : source i (rows u) = u := by
  funext j b
  obtain ⟨r,rfl⟩ := (bitIndex _).surjective b
  simp only [source,Equiv.symm_apply_apply,rows_index,Option.getD_some,gold_eq]

theorem rows_source (msg : List Raw) (size : msg.length = 2^depth i * (stage i).K)
    (ok : normalized msg) : rows (source i msg) = msg := by
  apply List.ext_getElem?
  intro k
  by_cases h : k < 2^depth i * (stage i).K
  · obtain ⟨⟨r,j⟩,eq⟩ := finProdFinEquiv.surjective (⟨k,h⟩ : Fin (2^depth i*(stage i).K))
    have pos : r.val * (stage i).K + j.val = k := by
      simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using congrArg Fin.val eq
    obtain ⟨x,hx,rep⟩ := source_index msg i r j size
    change source i msg j (bitIndex _ r) = baseValue x at rep
    rw [← pos,rows_index,rep,hx]
    exact congrArg some (Fin.ext (ZMod.val_natCast_of_lt (ok x (List.mem_of_getElem? hx))))
  rw [List.getElem?_eq_none (by rw [rows_size]; exact Nat.le_of_not_gt h),
    List.getElem?_eq_none (by rw [size]; exact Nat.le_of_not_gt h)]

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
