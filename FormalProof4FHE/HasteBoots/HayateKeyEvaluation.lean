module
public import FormalProof4FHE.HasteBoots.HayateKeyTransform
public import FormalProof4FHE.HasteBoots.HayateKeyPair

@[expose] public section
/-!
# Equality of the scalar reference and the public setup columns

The two transforms agree on the raw word at each physical index.
For the lifted key this includes the entire padded last block.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyEvaluation

open NativeFields (Goldilocks)
open HayateKeyTransform (evaluation dif transform)
open HayateKeyCodewords (Rows column raw)
open HayateProfiles (generator)
open WhirMultiProof (Raw)
open WhirBooleanRows (encode)
open WhirCosetEvaluation (value power_sum)
open Finset
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000

section
variable {F : Type} [Field F] (b d : ℕ) (a : ℕ → F) (x : F)

def pad (i : ℕ) := if i < 2^d then a i else 0

theorem padding (size : d ≤ b) : evaluation b (pad d a) x = evaluation d a x := by
  have le : 2^d ≤ (2^b : ℕ) := Nat.pow_le_pow_right (by decide) size
  unfold evaluation
  rw [← sum_subset (range_mono le) (f := fun i => x^i * pad d a i) (by
    intro i _ hi
    simp [pad,show ¬ i < 2^d from fun h => hi (mem_range.mpr h)])]
  apply sum_congr rfl
  intro i hi
  rw [pad,ite_eq_left (mem_range.mp hi)]

theorem boolean : evaluation d (encode d a) x = value d a x := by
  rw [power_sum,WhirAuxLinear.combine,evaluation,← Fin.sum_univ_eq_sum_range]
  rfl

end

variable {n : ℕ} (b d : ℕ) (rows : Rows n)

def reference (i : ℕ) (j : Fin n) : Raw :=
  raw (dif b (generator b) (pad d (encode d (rows j))) i)

theorem same (size : d ≤ b) (width : b ≤ 32) (i : ℕ) (lt : i < 2^b) :
    reference b d rows i = column b d rows i := by
  funext j
  rw [reference,transform _ _ _ _ (by omega) lt (fun h => HayateProfiles.half h width),
    padding b d _ _ size,boolean]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateKeyEvaluation
