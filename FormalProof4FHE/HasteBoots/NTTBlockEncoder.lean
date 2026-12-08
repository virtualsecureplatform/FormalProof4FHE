module

public import FormalProof4FHE.HasteBoots.NTTButterfly
public import FormalProof4FHE.HasteBoots.BlockEncoder

@[expose] public section

/-!
# Per-coordinate padded NTT encoding equals the PCS polynomial encoder

Native block-RS encoding initializes an N-element zero buffer, copies the m
message coefficients for one lane, transforms it, and interleaves the outputs.
The exact-arithmetic butterflies give the same word as BlockEncoder on the
injective bit-reversed odd-root domain. Machine buffers, lazy field residues
and the optimized Rust/concrete-ntt kernel still need refinement.
-/

open scoped BigOperators

namespace FormalProof4FHE.HasteBoots.NTTBlockEncoder

variable {F : Type} [Field F] {m b n : ℕ}

def padded (coefficients : Fin m → F) (index : Fin (2 ^ n)) : F :=
  if inside : index.val < m then coefficients ⟨index.val, inside⟩ else 0

/-- Zero initialization and prefix copy preserve the message polynomial. -/
theorem evaluate_padded (enough : m ≤ 2 ^ n) (coefficients : Fin m → F) (point : F) :
    NTTButterfly.evaluate (n := n) (padded (n := n) coefficients) point = ∑ index, coefficients index * point ^ index.val := by
  let term : ℕ → F := fun index => if inside : index < m then coefficients ⟨index, inside⟩ * point ^ index else 0
  have extent : (∑ index ∈ Finset.range (2 ^ n), term index) = ∑ index ∈ Finset.range m, term index := by
    symm
    apply Finset.sum_subset (Finset.range_mono enough)
    intro index _ outside
    simp only [Finset.mem_range] at outside
    simp [term, outside]
  have first : NTTButterfly.evaluate (n := n) (padded (n := n) coefficients) point = ∑ index ∈ Finset.range (2 ^ n), term index := by
    unfold NTTButterfly.evaluate
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro index _
    by_cases inside : index.val < m <;> simp [padded, term, inside]
  rw [first, extent, ← Fin.sum_univ_eq_sum_range]
  simp only [term, Fin.isLt, dite_eq_left]

/-- One base-field buffer per lane; output symbols are lane-minor. -/
def encode (psi : F) (input : Fin m → Fin b → F) : Fin (2 ^ n) → Fin b → F :=
  fun position lane => NTTButterfly.flatTransform n psi (psi ^ 2) (padded (fun index => input index lane)) position

/-- No encoder-refinement certificate is assumed for the field butterfly
algorithm: the exact source layout and all zero padding are proved here. -/
theorem encode_eq (psi : F) (root : IsPrimitiveRoot psi (2 ^ (n + 1)))
    (enough : m ≤ 2 ^ n) (input : Fin m → Fin b → F) :
    encode psi input = BlockEncoder.encode (NTTButterfly.domain n psi root) input := by
  funext position lane
  rw [encode, NTTButterfly.negacyclic_evaluation n psi root]
  change NTTButterfly.evaluate (padded (fun index => input index lane)) (NTTButterfly.nodes n psi position) = _
  exact evaluate_padded enough _ _

/-- A flat message with a partial final block has the same evaluation as
the block encoder whose missing coefficients are supplied as zeros. -/
theorem evaluate_flat_message (message : List F) (enough : m ≤ 2 ^ n)
    (fits : message.length ≤ m * b) (psi : F) (root : IsPrimitiveRoot psi (2 ^ (n+1)))
    (position : Fin (2 ^ n)) (lane : Fin b) :
    NTTButterfly.evaluate (fun index : Fin (2 ^ n) => message[index.val*b+lane.val]?.getD 0)
      (NTTButterfly.nodes n psi position) =
    BlockEncoder.encode (NTTButterfly.domain n psi root)
      (fun (index : Fin m) (component : Fin b) => message[index.val*b+component.val]?.getD 0)
      position lane := by
  let coeff := fun i : Fin m => message[i.val*b+lane.val]?.getD 0
  have padding : (fun index : Fin (2 ^ n) => message[index.val*b+lane.val]?.getD 0) =
      padded coeff := by
    funext index
    unfold padded
    split
    · rfl
    · rename_i outside
      have bound := Nat.mul_le_mul_right b (Nat.le_of_not_gt outside)
      rw [List.getElem?_eq_none (by omega : message.length ≤ index.val*b+lane.val)]
      rfl
  rw [padding, evaluate_padded enough]
  rfl

/-- Evaluate a stored row in its native strided layout and obtain the
block encoder applied to the corresponding table values. -/
theorem encode_stored {W : Type} (words : List W) (decode : W → F) (zero : W)
    (decodeZero : decode zero = 0) (input : Fin words.length → F)
    (stored : ∀ i, decode words[i.val] = input i)
    (fits : words.length ≤ m*b) (enough : m ≤ 2^n)
    (psi : F) (root : IsPrimitiveRoot psi (2^(n+1)))
    (position : Fin (2^n)) (lane : Fin b) :
    NTTButterfly.evaluate (fun i : Fin (2^n) => decode (words[i.val*b+lane.val]?.getD zero))
        (NTTButterfly.nodes n psi position) =
      BlockEncoder.encode (NTTButterfly.domain n psi root) (RowLayout.padded (m := m) input) position lane := by
  have lookup (j : Nat) : (words.map decode)[j]?.getD 0 = decode (words[j]?.getD zero) := by
    rw [List.getElem?_map]
    cases words[j]? <;> simp [decodeZero]
  have coeff : (fun (i : Fin m) (j : Fin b) => (words.map decode)[i.val*b+j.val]?.getD 0) =
      RowLayout.padded input := by
    funext i j
    rw [lookup]
    exact RowLayout.padded_stored words decode zero decodeZero input stored i j
  have result := NTTBlockEncoder.evaluate_flat_message (words.map decode) enough
    (by simpa only [List.length_map] using fits) psi root position lane
  rw [coeff] at result
  simpa only [lookup] using result

/-- Exact arithmetic native-layout codewords land in the actual distance code. -/
theorem encode_mem_code [NeZero b] (psi : F) (root : IsPrimitiveRoot psi (2 ^ (n + 1)))
    (enough : m ≤ 2 ^ n) (input : Fin m → Fin b → F) :
    encode psi input ∈ BlockCode.code (NTTButterfly.domain n psi root) m b := by
  rw [encode_eq psi root enough]
  exact BlockEncoder.encode_mem_code _ _

end FormalProof4FHE.HasteBoots.NTTBlockEncoder
