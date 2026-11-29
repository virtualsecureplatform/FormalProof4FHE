module

public import FormalProof4FHE.HasteBoots.NativeBabyBearKeySwitchBinding
public import FormalProof4FHE.HasteBoots.StoredBabyBearRowReadCost
public import FormalProof4FHE.HasteBoots.StoredDigestVectorReadCost

public section

namespace FormalProof4FHE.HasteBoots.StoredBabyBearKeySwitchReadCost

open InputIndexedOracle (Input)
open SolverOperationCost (Run)
open NativePrefixCodec (Codec)
open NativeGoldPbsSetupWire (bitsCodec switchingCodec keyCodec rootsCodec)
open NativeBabyBearKeySwitchBinding (Binding codec fields)

private structure Reader (A : Type) (wire : Codec A) where
  run : Input → Run (Option (A × Input))
  correct : ∀ bytes, (run bytes).value = wire.read bytes
  remaining : ∀ bytes value rest, (run bytes).value = some (value, rest) → rest.length ≤ bytes.length
  sized : ∀ bytes value rest, (run bytes).value = some (value, rest) →
    (wire.encode value).length + 9 * rest.length ≤ 9 * bytes.length
  charge : ℕ
  bounded : ∀ bytes, (run bytes).cost ≤ charge * (bytes.length + 1)

private def product {A B : Type} {a : Codec A} {b : Codec B}
    (first : Reader A a) (second : Reader B b) :
    Reader (A × B) (NativePrefixCodec.product a b) where
  run bytes :=
    let left := first.run bytes
    match left.value with
    | none => ⟨none, left.cost + 3⟩
    | some (value, rest) =>
      let right := second.run rest
      ⟨right.value.map (fun (next, tail) => ((value, next), tail)), left.cost + right.cost + 5⟩
  correct bytes := by
    change _ = (a.read bytes).bind _
    rw [← first.correct]
    cases h : (first.run bytes).value with
    | none => simp only [h, Option.bind_none]
    | some pair =>
      rcases pair with ⟨value, rest⟩
      simp only [h, Option.bind_some, second.correct]

  remaining bytes value rest found := by
    cases h : (first.run bytes).value with
    | none => simp only [h] at found; contradiction
    | some pair =>
      rcases pair with ⟨left, tail⟩
      simp only [h] at found
      obtain ⟨⟨right, last⟩, next, same⟩ := Option.map_eq_some_iff.mp found
      cases same
      exact (second.remaining tail right last next).trans (first.remaining bytes left tail h)
  sized bytes value rest found := by
    cases h : (first.run bytes).value with
    | none => simp only [h] at found; contradiction
    | some pair =>
      rcases pair with ⟨left, tail⟩
      simp only [h] at found
      obtain ⟨⟨right, last⟩, next, same⟩ := Option.map_eq_some_iff.mp found
      cases same
      have aSize := first.sized bytes left tail h
      have bSize := second.sized tail right last next
      change (a.encode left ++ b.encode right).length + 9 * last.length ≤ 9 * bytes.length
      rw [List.length_append]
      omega
  charge := first.charge + second.charge + 5
  bounded bytes := by
    have firstBound := first.bounded bytes
    cases h : (first.run bytes).value with
    | none =>
      simp only [h, Nat.add_mul]
      omega
    | some pair =>
      rcases pair with ⟨value, rest⟩
      have length := first.remaining bytes value rest h
      have bound := (second.bounded rest).trans
        (Nat.mul_le_mul_left second.charge (Nat.add_le_add_right length 1))
      simp only [h, Nat.add_mul]
      omega

private def transport {A B : Type} {wire : Codec A} (reader : Reader A wire) (equiv : A ≃ B) :
    Reader B (NativePrefixCodec.transport wire equiv) where
  run bytes :=
    let parsed := reader.run bytes
    ⟨parsed.value.map (fun (value, tail) => (equiv value, tail)), parsed.cost + 2⟩
  correct bytes := by
    change (reader.run bytes).value.map _ = (wire.read bytes).map _
    rw [reader.correct]

  remaining bytes value rest found := by
    obtain ⟨⟨old, tail⟩, parsed, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    exact reader.remaining bytes old rest parsed
  sized bytes value rest found := by
    obtain ⟨⟨old, tail⟩, parsed, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    change (wire.encode (equiv.symm (equiv old))).length + _ ≤ _
    rw [Equiv.symm_apply_apply]
    exact reader.sized bytes old rest parsed
  charge := reader.charge + 2
  bounded bytes := by
    have bound := reader.bounded bytes
    change (reader.run bytes).cost + 2 ≤ (reader.charge + 2) * (bytes.length + 1)
    rw [Nat.add_mul]
    omega

private def usize : Reader _ NativePrefixCodec.usize :=
  ⟨IntegerPrefixCost.readUsize, fun _ => rfl,
    fun bytes value rest found => (IntegerPrefixCost.readUsize_remaining bytes value rest found).1.le,
    (fun bytes value rest found => by
      have h := (IntegerPrefixCost.readUsize_remaining bytes value rest found).1
      have size := NativeUsizeMessage.encode_length value
      change (NativeUsizeMessage.encode value).length + _ ≤ _
      omega),
    101, fun bytes => by have bound := IntegerPrefixCost.readUsize_cost bytes; omega⟩

private def bits : Reader _ bitsCodec where
  run bytes :=
    let parsed := usize.run bytes
    ⟨parsed.value.bind (fun (word, rest) =>
      if fits : word.val < 2^32 then some (⟨word.val, fits⟩, rest) else none), parsed.cost + 3⟩
  correct bytes := by
    change (usize.run bytes).value.bind _ = _
    rw [usize.correct]
    rfl

  remaining bytes value rest found := by
    obtain ⟨⟨word, tail⟩, header, accepted⟩ := Option.bind_eq_some_iff.mp found
    change (if fits : word.val < 2^32 then
      some ((⟨word.val, fits⟩ : NativeGoldPbsDigits.Bits), tail) else none) = _ at accepted
    split at accepted
    · have same : tail = rest := congrArg Prod.snd (Option.some.inj accepted)
      rw [← same]
      exact usize.remaining bytes word tail header
    · contradiction
  sized bytes value rest found := by
    obtain ⟨⟨word, tail⟩, header, accepted⟩ := Option.bind_eq_some_iff.mp found
    change (if fits : word.val < 2^32 then
      some ((⟨word.val, fits⟩ : NativeGoldPbsDigits.Bits), tail) else none) = _ at accepted
    split at accepted
    · rename_i fits
      cases accepted
      have len := (IntegerPrefixCost.readUsize_remaining bytes word rest header).1
      have size := NativeUsizeMessage.encode_length (NativeGoldPbsSetupWire.bitsWord ⟨word.val, fits⟩)
      change (NativeUsizeMessage.encode (NativeGoldPbsSetupWire.bitsWord ⟨word.val, fits⟩)).length + _ ≤ _
      omega
    · contradiction
  charge := usize.charge + 3
  bounded bytes := by
    have bound := usize.bounded bytes
    change (usize.run bytes).cost + 3 ≤ (usize.charge + 3) * (bytes.length + 1)
    rw [Nat.add_mul]
    omega

private def digest : Reader _ NativeByteCodec.digest where
  run bytes :=
    let parsed := FixedByteReadCost.read 64 bytes
    ⟨parsed.value.map (fun (root, rest) => (root.get, rest)), parsed.cost + 2⟩
  correct := FixedByteReadCost.read_value 64

  remaining bytes value rest found := by
    obtain ⟨⟨root, tail⟩, parsed, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    have parts := congrArg List.length (FixedByteReadCost.read_some 64 bytes root rest parsed)
    simp only [List.length_append] at parts
    omega
  sized bytes value rest found := by
    obtain ⟨⟨root, tail⟩, parsed, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    have parts := congrArg List.length (FixedByteReadCost.read_some 64 bytes root rest parsed)
    simp only [List.length_append, Vector.length_toList] at parts
    change (List.ofFn root.get).length + _ ≤ _
    rw [List.length_ofFn]
    omega
  charge := 454
  bounded bytes := by
    have bound := FixedByteReadCost.read_cost 64 bytes
    have width := Nat.min_le_left 64 bytes.length
    change (FixedByteReadCost.read 64 bytes).cost + 2 ≤ 454 * (bytes.length + 1)
    omega

private def roots : Reader _ rootsCodec where
  run bytes :=
    let parsed := StoredDigestVectorReadCost.read bytes
    ⟨parsed.value.map (fun (values, rest) => (StoredDigestVectorReadCost.view values, rest)),
      parsed.cost + 3 * bytes.length + 3⟩
  correct := StoredDigestVectorReadCost.read_value

  remaining bytes value rest found := by
    obtain ⟨⟨values, tail⟩, parsed, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    have bound := StoredDigestVectorReadCost.read_size bytes values rest parsed
    omega
  sized bytes value rest found := by
    obtain ⟨⟨values, tail⟩, parsed, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    have bound := StoredDigestVectorReadCost.read_size bytes values rest parsed
    have body (roots : List NativeRootMessage.Digest) :
        (roots.flatMap (fun root => List.ofFn root)).length = 64 * roots.length := by
      induction roots with
      | nil => simp
      | cons head tail ih => simp only [List.flatMap_cons, List.length_append, List.length_ofFn,
          List.length_cons, ih]; omega
    change (NativeUsizeMessage.encode _ ++
      (values.val.map Vector.get).flatMap (fun root => List.ofFn root)).length + _ ≤ _
    have header := NativeUsizeMessage.encode_length
      (⟨(StoredDigestVectorReadCost.view values).val.length, (StoredDigestVectorReadCost.view values).property⟩)
    rw [List.length_append, body, List.length_map]
    omega
  charge := 570
  bounded bytes := by
    have bound := StoredDigestVectorReadCost.read_cost bytes
    have divided := Nat.div_le_self bytes.length 64
    change (StoredDigestVectorReadCost.read bytes).cost + 3 * bytes.length + 3 ≤
      570 * (bytes.length + 1)
    omega

private def row : Reader _ NativeBabyBearWordCodec.rowCodec :=
  ⟨StoredBabyBearRowReadCost.read, StoredBabyBearRowReadCost.read_value,
    fun bytes value rest found => (StoredBabyBearRowReadCost.read_remaining bytes value rest found).le,
    (fun bytes value rest found => by
      have sized := VectorWireReadCost.read_size StoredBabyBearRowReadCost.readWord (fun _ => 0)
        (fun input word tail accepted => by
          have h := StoredBabyBearRowReadCost.readWord_remaining input word tail accepted
          omega) bytes value rest found
      have weight (vals : List NativeFieldRepresentation.BabyWord) :
          VectorWireReadCost.weight (fun _ => 0) vals = vals.length := by
        induction vals with
        | nil => rfl
        | cons head tail ih => simp [VectorWireReadCost.weight, ih, Nat.add_comm]
      have body (vals : List NativeFieldRepresentation.BabyWord) :
          (vals.flatMap NativeFieldWire.baby).length ≤ 9 * vals.length := by
        induction vals with
        | nil => simp
        | cons head tail ih =>
          have h := NativeUsizeMessage.encode_length (NativeFieldWire.babyU64 head)
          change (NativeFieldWire.baby head).length ≤ 9 at h
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          omega
      have header := NativeUsizeMessage.encode_length ⟨value.val.length, value.property⟩
      change (NativeUsizeMessage.encode ⟨value.val.length, value.property⟩ ++
        value.val.flatMap NativeFieldWire.baby).length + _ ≤ _
      rw [List.length_append]
      rw [weight] at sized
      have h := body value.val
      omega),
    113, fun bytes => by have bound := StoredBabyBearRowReadCost.read_cost bytes; omega⟩

private def word : Reader _ NativeBabyBearWordCodec.wordCodec :=
  ⟨StoredBabyBearRowReadCost.readWord, StoredBabyBearRowReadCost.readWord_value,
    fun bytes value rest found => (StoredBabyBearRowReadCost.readWord_remaining bytes value rest found).le,
    (fun bytes value rest found => by
      have h := StoredBabyBearRowReadCost.readWord_remaining bytes value rest found
      have size := NativeUsizeMessage.encode_length (NativeFieldWire.babyU64 value)
      change (NativeUsizeMessage.encode (NativeFieldWire.babyU64 value)).length + _ ≤ _
      omega),
    104, StoredBabyBearRowReadCost.readWord_bounded⟩

private def switching : Reader _ switchingCodec :=
  transport (product usize (product usize (product bits usize)))
    NativeGoldPbsSetupWire.switchingFields.symm

private def key : Reader _ keyCodec :=
  transport (product switching (product digest roots)) NativeGoldPbsSetupWire.keyFields.symm

private def binding : Reader Binding codec :=
  transport (product key (product usize (product roots (product row (product row
    (product word (product roots (product roots digest)))))))) fields.symm

def read (bytes : Input) : Run (Option (Binding × Input)) :=
  binding.run bytes

theorem read_value (bytes : Input) : (read bytes).value = codec.read bytes :=
  binding.correct bytes

theorem read_remaining (bytes : Input) (value : Binding) (rest : Input)
    (found : (read bytes).value = some (value, rest)) : rest.length ≤ bytes.length :=
  binding.remaining bytes value rest found

theorem read_encoded_size (bytes : Input) (value : Binding) (rest : Input)
    (found : (read bytes).value = some (value, rest)) :
    (codec.encode value).length + 9 * rest.length ≤ 9 * bytes.length :=
  binding.sized bytes value rest found

theorem read_cost (bytes : Input) : (read bytes).cost ≤ 4500 * (bytes.length + 1) := by
  exact (binding.bounded bytes).trans (Nat.mul_le_mul_right _ (show binding.charge ≤ 4500 by decide))

end FormalProof4FHE.HasteBoots.StoredBabyBearKeySwitchReadCost
