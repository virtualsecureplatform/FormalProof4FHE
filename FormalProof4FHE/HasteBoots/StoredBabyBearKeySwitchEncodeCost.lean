module

public import FormalProof4FHE.HasteBoots.StoredBabyBearKeySwitchReadCost
public import FormalProof4FHE.HasteBoots.BytePrefixMatchCost
public import FormalProof4FHE.HasteBoots.StoredDigestVectorCost

public section

namespace FormalProof4FHE.HasteBoots.StoredBabyBearKeySwitchEncodeCost

open InputIndexedOracle (Input)
open SolverOperationCost (Run)
open NativePrefixCodec (Codec)
open NativeBabyBearKeySwitchBinding (Binding codec fields)

private structure Encoder (A : Type) (wire : Codec A) where
  run : A → Run Input
  correct : ∀ value, (run value).value = wire.encode value
  charge : ℕ
  bounded : ∀ value, (run value).cost ≤ charge * ((run value).value.length + 1)

private def product {A B : Type} {a : Codec A} {b : Codec B}
    (first : Encoder A a) (second : Encoder B b) :
    Encoder (A × B) (NativePrefixCodec.product a b) where
  run value :=
    let left := first.run value.1
    let right := second.run value.2
    let joined := RowEncodingCost.append left.value right.value
    ⟨joined.value, left.cost + right.cost + joined.cost + 3⟩
  correct value := by
    change (RowEncodingCost.append _ _).value = a.encode value.1 ++ b.encode value.2
    rw [RowEncodingCost.append_value, first.correct, second.correct]

  charge := first.charge + second.charge + 7
  bounded value := by
    have aBound := first.bounded value.1
    have bBound := second.bounded value.2
    simp only [RowEncodingCost.append_cost, RowEncodingCost.append_value, List.length_append,
      Nat.add_mul, Nat.mul_add, Nat.mul_one]
    nlinarith

private def transport {A B : Type} {wire : Codec A} (encoder : Encoder A wire) (equiv : A ≃ B) :
    Encoder B (NativePrefixCodec.transport wire equiv) where
  run value :=
    let encoded := encoder.run (equiv.symm value)
    ⟨encoded.value, encoded.cost + 2⟩
  correct value := encoder.correct (equiv.symm value)

  charge := encoder.charge + 2
  bounded value := by
    have bound := encoder.bounded (equiv.symm value)
    change (encoder.run (equiv.symm value)).cost + 2 ≤
      (encoder.charge + 2) * ((encoder.run (equiv.symm value)).value.length + 1)
    rw [Nat.add_mul]
    omega

private def usize : Encoder _ NativePrefixCodec.usize :=
  ⟨IntegerEncodingCost.encode, IntegerEncodingCost.encode_value, 59,
    fun value => by have h := IntegerEncodingCost.encode_cost value; omega⟩

private def bits : Encoder _ NativeGoldPbsSetupWire.bitsCodec :=
  ⟨fun value => IntegerEncodingCost.encode (NativeGoldPbsSetupWire.bitsWord value),
    fun value => IntegerEncodingCost.encode_value (NativeGoldPbsSetupWire.bitsWord value), 59,
    fun value => by have h := IntegerEncodingCost.encode_cost (NativeGoldPbsSetupWire.bitsWord value); omega⟩

private def digest : Encoder _ NativeByteCodec.digest where
  run root :=
    let bytes := List.ofFn root
    ⟨bytes, 193⟩
  correct _ := rfl
  charge := 193
  bounded root := by change 193 ≤ 193 * ((List.ofFn root).length + 1); omega

private theorem length_le_flatMap {A : Type} (encode : A → Input)
    (positive : ∀ value, 1 ≤ (encode value).length) (values : List A) :
    values.length ≤ (values.flatMap encode).length := by
  induction values with
  | nil => simp
  | cons head tail ih =>
    have h := positive head
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private def roots : Encoder _ NativeGoldPbsSetupWire.rootsCodec where
  run values :=
    let packed := values.val.map Vector.ofFn
    let encoded := StoredDigestVectorCost.encode
      ⟨packed, by simpa only [packed, List.length_map] using values.property⟩
    ⟨encoded.value, encoded.cost + 196 * values.val.length + 3⟩
  correct values := by
    rw [show _ = _ from StoredDigestVectorCost.encode_value
      ⟨values.val.map Vector.ofFn, by simpa only [List.length_map] using values.property⟩]
    congr 1
    apply Subtype.ext
    simp only [StoredDigestVectorReadCost.view, List.map_map]
    have same : (Vector.get ∘ Vector.ofFn : NativeRootMessage.Digest → NativeRootMessage.Digest) = id := by
      funext root i
      simp
    rw [same, List.map_id]

  charge := 526
  bounded values := by
    let packed : StoredDigestVectorReadCost.Roots :=
      ⟨values.val.map Vector.ofFn, by simpa only [List.length_map] using values.property⟩
    have packedLength : packed.val.length = values.val.length := List.length_map _
    have cost := StoredDigestVectorCost.encode_cost packed
    have count := length_le_flatMap (fun root : StoredDigestVectorReadCost.Root => root.toList)
      (fun root => by simp) packed.val
    have body := StoredDigestVectorCost.body_value packed.val
    have payload : packed.val.length ≤ (StoredDigestVectorCost.encode packed).value.length := by
      simp only [StoredDigestVectorCost.encode, RowEncodingCost.append_value, List.length_append, body]
      omega
    change (StoredDigestVectorCost.encode packed).cost + 196 * values.val.length + 3 ≤
      526 * ((StoredDigestVectorCost.encode packed).value.length + 1)
    omega

private def word : Encoder _ NativeBabyBearWordCodec.wordCodec :=
  ⟨fun value => IntegerEncodingCost.encode (NativeFieldWire.babyU64 value),
    fun value => IntegerEncodingCost.encode_value (NativeFieldWire.babyU64 value), 59,
    fun value => by have h := IntegerEncodingCost.encode_cost (NativeFieldWire.babyU64 value); omega⟩

private def row : Encoder _ NativeBabyBearWordCodec.rowCodec where
  run values :=
    let words := values.val.map NativeFieldWire.babyU64
    let encoded := RowEncodingCost.encode
      ⟨words, by simpa only [words, List.length_map] using values.property⟩
    ⟨encoded.value, encoded.cost + 5 * values.val.length + 3⟩
  correct values := by
    change (RowEncodingCost.encode _).value = _
    rw [RowEncodingCost.encode_value]
    simp only [NativeLookupRequestWire.rowCodec, NativeBabyBearWordCodec.rowCodec,
      NativePrefixCodec.vector, NativeBabyBearWordCodec.wordCodec, List.length_map, List.flatMap_map]
    rfl

  charge := 100
  bounded values := by
    let words : NativeLookupRequestWire.Row :=
      ⟨values.val.map NativeFieldWire.babyU64, by simpa only [List.length_map] using values.property⟩
    have wordsLength : words.val.length = values.val.length := List.length_map _
    have cost := RowEncodingCost.encode_cost words
    have count := length_le_flatMap NativeUsizeMessage.encode
      (fun word => by unfold NativeUsizeMessage.encode; split_ifs <;> simp) words.val
    have payload : words.val.length ≤ (RowEncodingCost.encode words).value.length := by
      simp only [RowEncodingCost.encode, RowEncodingCost.append_value, List.length_append,
        RowEncodingCost.words_value]
      omega
    change (RowEncodingCost.encode words).cost + 5 * values.val.length + 3 ≤
      100 * ((RowEncodingCost.encode words).value.length + 1)
    omega

private def switching : Encoder _ NativeGoldPbsSetupWire.switchingCodec :=
  transport (product usize (product usize (product bits usize)))
    NativeGoldPbsSetupWire.switchingFields.symm

private def key : Encoder _ NativeGoldPbsSetupWire.keyCodec :=
  transport (product switching (product digest roots)) NativeGoldPbsSetupWire.keyFields.symm

private def binding : Encoder Binding codec :=
  transport (product key (product usize (product roots (product row (product row
    (product word (product roots (product roots digest)))))))) fields.symm

def encode (value : Binding) : Run Input := binding.run value

theorem encode_value (value : Binding) : (encode value).value = codec.encode value :=
  binding.correct value

theorem encode_cost (value : Binding) : (encode value).cost ≤ 3500 * ((codec.encode value).length + 1) := by
  rw [← encode_value]
  exact (binding.bounded value).trans (Nat.mul_le_mul_right _ (show binding.charge ≤ 3500 by decide))

def decode (bytes : Input) : Run (Option Binding) :=
  let parsed := StoredBabyBearKeySwitchReadCost.read bytes
  match parsed.value with
  | some (value, []) =>
    let encoded := encode value
    let equal := BytePrefixMatchCost.equal encoded.value bytes
    ⟨if equal.value then some value else none, parsed.cost + encoded.cost + equal.cost + 5⟩
  | _ => ⟨none, parsed.cost + 3⟩

theorem decode_value (bytes : Input) :
    (decode bytes).value = NativeExactCodec.read codec bytes := by
  rw [NativeExactCodec.read, ← StoredBabyBearKeySwitchReadCost.read_value]
  cases parsed : (StoredBabyBearKeySwitchReadCost.read bytes).value with
  | none => simp only [decode, parsed, Option.bind_none]
  | some pair =>
    rcases pair with ⟨value, rest⟩
    cases rest with
    | nil =>
      simp only [decode, parsed, Option.bind_some, BytePrefixMatchCost.equal_value, encode_value,
        decide_eq_true_eq, true_and]
    | cons head tail =>
      simp only [decode, parsed, Option.bind_some, List.cons_ne_nil, false_and, ite_false]

theorem decode_cost (bytes : Input) : (decode bytes).cost ≤ 36100 * (bytes.length + 1) := by
  have read := StoredBabyBearKeySwitchReadCost.read_cost bytes
  cases parsed : (StoredBabyBearKeySwitchReadCost.read bytes).value with
  | none => simp only [decode, parsed]; omega
  | some pair =>
    rcases pair with ⟨value, rest⟩
    cases rest with
    | nil =>
      have size := StoredBabyBearKeySwitchReadCost.read_encoded_size bytes value [] parsed
      have encoded := encode_cost value
      have compared := BytePrefixMatchCost.equal_cost (encode value).value bytes
      have width := Nat.min_le_right (encode value).value.length bytes.length
      simp only [decode, parsed, List.length_nil] at *
      omega
    | cons head tail => simp only [decode, parsed]; omega

def readIncrementSource (bytes : Input) : Run (Option NativeCanonicalLookupWire.Source) :=
  let parsed := decode bytes
  ⟨parsed.value.bind (fun value =>
    if value.degree.val = 6 then NativeBabyBearKeySwitchBinding.incrementSource value 7 else none),
    parsed.cost + 20⟩

theorem readIncrementSource_value (bytes : Input) :
    (readIncrementSource bytes).value =
      NativeBabyBearKeySwitchBinding.readBabyBearIncrementSource bytes := by
  change (decode bytes).value.bind _ = _
  rw [decode_value]
  rfl

theorem readIncrementSource_cost (bytes : Input) :
    (readIncrementSource bytes).cost ≤ 36120 * (bytes.length + 1) := by
  have bound := decode_cost bytes
  change (decode bytes).cost + 20 ≤ _
  omega

end FormalProof4FHE.HasteBoots.StoredBabyBearKeySwitchEncodeCost
