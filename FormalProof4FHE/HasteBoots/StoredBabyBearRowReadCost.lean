module

public import FormalProof4FHE.HasteBoots.NativeBabyBearWordCodec
public import FormalProof4FHE.HasteBoots.VectorWireReadCost

@[expose] public section

namespace FormalProof4FHE.HasteBoots.StoredBabyBearRowReadCost

open InputIndexedOracle (Input)
open SolverOperationCost (Run)
open NativeFieldRepresentation (BabyWord)
open NativeBabyBearWordCodec (Row wordCodec rowCodec)

def readWord (bytes : Input) : Run (Option (BabyWord × Input)) :=
  let parsed := IntegerPrefixCost.readUsize bytes
  ⟨parsed.value.bind fun (word, rest) =>
    if fits : word.val < NativeFields.babyBearModulus then some (⟨word.val, fits⟩, rest) else none,
    parsed.cost + 3⟩

theorem readWord_value (bytes : Input) : (readWord bytes).value = wordCodec.read bytes := by
  simp only [readWord, IntegerPrefixCost.readUsize_value, wordCodec, NativePrefixCodec.usize]

theorem readWord_cost (bytes : Input) : (readWord bytes).cost ≤ 104 := by
  have bound := IntegerPrefixCost.readUsize_cost bytes
  change (IntegerPrefixCost.readUsize bytes).cost + 3 ≤ 104
  omega

theorem readWord_remaining (bytes : Input) (value : BabyWord) (rest : Input)
    (parsed : (readWord bytes).value = some (value, rest)) : rest.length < bytes.length := by
  obtain ⟨⟨word, tail⟩, header, found⟩ := Option.bind_eq_some_iff.mp parsed
  by_cases fits : word.val < NativeFields.babyBearModulus
  · change (if h : word.val < NativeFields.babyBearModulus then
      some ((⟨word.val, h⟩ : BabyWord), tail) else none) = _ at found
    rw [dite_eq_left fits] at found
    have same : tail = rest := congrArg Prod.snd (Option.some.inj found)
    exact same ▸ (IntegerPrefixCost.readUsize_remaining bytes word tail header).1
  · change (if h : word.val < NativeFields.babyBearModulus then
      some ((⟨word.val, h⟩ : BabyWord), tail) else none) = _ at found
    rw [dite_eq_right fits] at found
    contradiction

theorem readWord_bounded (bytes : Input) : (readWord bytes).cost ≤ 104 * (bytes.length + 1) := by
  have bound := readWord_cost bytes
  omega

theorem readWord_success_cost (bytes : Input) (value : BabyWord) (rest : Input)
    (parsed : (readWord bytes).value = some (value, rest)) :
    (readWord bytes).cost ≤ 104 * (bytes.length - rest.length) + 1 := by
  have bound := readWord_cost bytes
  have progress := readWord_remaining bytes value rest parsed
  omega

def read (bytes : Input) : Run (Option (Row × Input)) :=
  VectorWireReadCost.read readWord bytes

theorem read_value (bytes : Input) : (read bytes).value = rowCodec.read bytes :=
  VectorWireReadCost.read_value readWord wordCodec readWord_value bytes

theorem read_cost (bytes : Input) : (read bytes).cost ≤ 110 * (bytes.length + 1) + 3 :=
  VectorWireReadCost.read_cost readWord 104 (by decide) readWord_bounded readWord_success_cost
    readWord_remaining bytes

theorem read_remaining (bytes : Input) (row : Row) (rest : Input)
    (parsed : (read bytes).value = some (row, rest)) : rest.length < bytes.length := by
  have sized := VectorWireReadCost.read_size readWord (fun _ => 0)
    (fun bytes value rest found => by
      have progress := readWord_remaining bytes value rest found
      omega) bytes row rest parsed
  omega

theorem read_success_cost (bytes : Input) (row : Row) (rest : Input)
    (parsed : (read bytes).value = some (row, rest)) :
    (read bytes).cost ≤ 110 * (bytes.length - rest.length) + 1 :=
  VectorWireReadCost.read_success_cost readWord 104 (by decide) readWord_success_cost
    readWord_remaining bytes row rest parsed

end FormalProof4FHE.HasteBoots.StoredBabyBearRowReadCost
