module

public import FormalProof4FHE.HasteBoots.NativeFieldVector
public import FormalProof4FHE.HasteBoots.NativeExtensionFields
public import FormalProof4FHE.HasteBoots.CanonicalExtensionSampler

@[expose] public section

/-!
# Typed assembly of completed native coefficient requests

Conversion preserves each accepted canonical integer exactly. Extension
assembly reads element*degree+coordinate, without further oracle operations.
The concrete bases are the native degree-3/6 power bases, not the PCS bases.
This is a mathematical conversion bridge; Rust lazy/Montgomery storage and
extension-basis descriptor bytes still require checked correspondence.
-/

namespace FormalProof4FHE.HasteBoots.NativeFieldAssembly

open NativeFieldVector

noncomputable section

def coefficients (p count : ℕ) (values : List ℕ) (length : values.length = count) :
    Fin count → ZMod p := fun i => (values[i.val]'(by omega) : ZMod p)

theorem coefficients_canonical (p count : ℕ) (values : List ℕ)
    (length : values.length = count) (valid : ∀ v ∈ values, v < p) (i : Fin count) :
    (coefficients p count values length i).val = values[i.val]'(by omega) := by
  apply ZMod.val_natCast_of_lt
  exact valid _ (List.getElem_mem (by omega))

def assemble {p degree : ℕ} {K : Type} [AddCommGroup K] [Module (ZMod p) K]
    (basis : Module.Basis (Fin degree) (ZMod p) K) (count : ℕ)
    (values : List ℕ) (length : values.length = count * degree) : Fin count → K :=
  CanonicalExtensionSampler.assemble basis (coefficients p (count * degree) values length)

theorem assemble_canonical_coordinate {p degree : ℕ} {K : Type}
    [AddCommGroup K] [Module (ZMod p) K]
    (basis : Module.Basis (Fin degree) (ZMod p) K) (count : ℕ)
    (values : List ℕ) (length : values.length = count * degree)
    (valid : ∀ v ∈ values, v < p) (element : Fin count) (coordinate : Fin degree) :
    (basis.equivFun (assemble basis count values length element) coordinate).val =
      values[coordinate.val + degree * element.val]'(by
        have := (finProdFinEquiv (element, coordinate)).isLt
        change coordinate.val + degree * element.val < count * degree at this
        omega) := by
  rw [assemble, CanonicalExtensionSampler.assemble_coordinate]
  exact coefficients_canonical p (count * degree) values length valid _

/-- The actual online request, including its final receipt, supplies the
length and canonical bounds needed for pure typed extension assembly. -/
theorem finished_request_coordinate {p degree : ℕ} {K : Type}
    [AddCommGroup K] [Module (ZMod p) K]
    (basis : Module.Basis (Fin degree) (ZMod p) K) (fuel count : ℕ)
    (transcript : NativeTranscript.Transcript) (label : InputIndexedOracle.Input)
    (world : InputIndexedOracle.World) (state : State) (result : NativeTranscript.Transcript)
    (finished : (OracleProgram.run (request p fuel transcript label (count * degree)) world).run.1 =
      .finished state result) (element : Fin count) (coordinate : Fin degree) :
    let length := request_finished_length p fuel transcript label (count * degree) world state result finished
    (basis.equivFun (assemble basis count state.values length element) coordinate).val =
      state.values[(finProdFinEquiv (element, coordinate)).val]'(by
        have _length := request_finished_length p fuel transcript label (count * degree) world state result finished
        omega) := by
  have valid := request_values_valid p fuel transcript label (count * degree) world
  rw [finished] at valid
  exact assemble_canonical_coordinate basis count state.values _ valid element coordinate

/-- Concrete native Goldilocks grouping, with three consecutive coefficients per value. -/
def goldilocks (count : ℕ) (values : List ℕ) (length : values.length = count * 3) :
    Fin count → NativeExtensionFields.Goldilocks3 :=
  assemble NativeExtensionFields.goldilocksBasis count values length

/-- The compiled element stride and coefficient offsets select the same
flat word as typed Goldilocks assembly. -/
theorem goldilocks_coordinate_at_byte_offset (count : ℕ) (values : List ℕ)
    (length : values.length = count * 3) (valid : ∀ v ∈ values, v < NativeFields.goldilocksModulus)
    (element : Fin count) (coordinate : Fin 3) :
    (NativeExtensionFields.goldilocksBasis.equivFun (goldilocks count values length element)
      coordinate).val = values[(24 * element.val + 8 * coordinate.val) / 8]'(by omega) := by
  have offset : (24 * element.val + 8 * coordinate.val) / 8 = coordinate.val + 3 * element.val := by
    omega
  simpa only [goldilocks, offset] using
    assemble_canonical_coordinate NativeExtensionFields.goldilocksBasis count values length valid
      element coordinate

/-- The three stores for one element and the stores for distinct elements
have disjoint eight-byte regions. -/
theorem goldilocks_coordinate_byte_disjoint {count : ℕ}
    (element other : Fin count) (coordinate otherCoordinate : Fin 3)
    (firstByte otherByte : Fin 8)
    (same : 24 * element.val + 8 * coordinate.val + firstByte.val =
      24 * other.val + 8 * otherCoordinate.val + otherByte.val) :
    element = other ∧ coordinate = otherCoordinate ∧ firstByte = otherByte := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega

/-- The compiler's vector length guard is exactly the signed pointer
displacement bound for an allocation of 24 bytes per element. -/
theorem goldilocks_vector_allocation_bound (count : ℕ) :
    24 * count ≤ 9223372036854775807 ↔ count ≤ 384307168202282325 := by
  omega

/-- The final byte of every coefficient lies within the requested allocation,
and every byte address is representable as a nonnegative signed 64-bit offset. -/
theorem goldilocks_coordinate_store_in_bounds {count : ℕ}
    (fits : count ≤ 384307168202282325) (element : Fin count) (coordinate : Fin 3) :
    24 * element.val + 8 * coordinate.val + 8 ≤ 24 * count ∧
      24 * element.val + 8 * coordinate.val + 7 < 9223372036854775808 := by
  have inRange : element.val < count := element.isLt
  have coefficientInRange : coordinate.val < 3 := coordinate.isLt
  omega

/-- The compiled allocation size multiplication returns the exact byte count
on the guarded branch. -/
theorem goldilocks_vector_allocation_word (count : BitVec 64)
    (fits : count.toNat ≤ 384307168202282325) :
    (count * (24 : BitVec 64)).toNat = 24 * count.toNat := by
  rw [BitVec.toNat_mul]
  change count.toNat * 24 % 18446744073709551616 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Computing the element stride and lane offset in machine words
preserves the address of every stored coefficient. -/
theorem goldilocks_coordinate_offset_word {count : ℕ}
    (fits : count ≤ 384307168202282325) (element : Fin count) (coordinate : Fin 3) :
    ((BitVec.ofNat 64 element.val * 24 + BitVec.ofNat 64 coordinate.val * 8).toNat) =
      24 * element.val + 8 * coordinate.val := by
  have bound := (goldilocks_coordinate_store_in_bounds fits element coordinate).2
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  change ((element.val % 18446744073709551616 * 24) % 18446744073709551616 +
      (coordinate.val % 18446744073709551616 * 8) % 18446744073709551616) %
        18446744073709551616 = _
  rw [Nat.mod_eq_of_lt (by omega : element.val < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : coordinate.val < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : element.val * 24 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : coordinate.val * 8 < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : element.val * 24 + coordinate.val * 8 < 18446744073709551616)]
  omega

/-- In an allocated vector the compiled increment is exact, and its
exit test is true precisely after storing the last element. -/
theorem goldilocks_vector_loop_step (count index : BitVec 64)
    (fits : count.toNat ≤ 384307168202282325) (active : index.toNat < count.toNat) :
    (index + 1).toNat = index.toNat + 1 ∧
      ((index + 1 = count) ↔ index.toNat + 1 = count.toNat) ∧
      (index + 1 ≠ count → (index + 1).toNat < count.toNat) := by
  have nextWord : (index + 1).toNat = index.toNat + 1 := by
    rw [BitVec.toNat_add]
    change (index.toNat + 1) % 18446744073709551616 = _
    exact Nat.mod_eq_of_lt (by omega)
  have exit : (index + 1 = count) ↔ index.toNat + 1 = count.toNat := by
    rw [← nextWord]
    constructor
    · exact congrArg BitVec.toNat
    · exact BitVec.eq_of_toNat_eq
  refine ⟨nextWord, exit, ?_⟩
  intro continues
  have notLast := mt exit.mpr continues
  omega

/-- The compiled i128-to-i64 truncation preserves an accepted canonical
Goldilocks coefficient and encodes the same eight bytes as the wire model. -/
theorem goldilocks_accepted_coefficient_word (candidate : BitVec 128)
    (accepted : candidate.toNat < NativeFields.goldilocksModulus) :
    let word := candidate.truncate 64
    word.toNat = candidate.toNat ∧
      TranscriptFrame.littleEndian 8 word.toNat =
        TranscriptFrame.littleEndian 8 candidate.toNat := by
  have fits : candidate.toNat < 2 ^ 64 :=
    accepted.trans (by decide : NativeFields.goldilocksModulus < 2 ^ 64)
  have value : (candidate.truncate 64).toNat = candidate.toNat := by
    change candidate.toNat % (2 ^ 64) = _
    exact Nat.mod_eq_of_lt fits
  exact ⟨value, congrArg (TranscriptFrame.littleEndian 8) value⟩

/-- Concrete native BabyBear grouping, with six consecutive coefficients per value. -/
def babyBear (count : ℕ) (values : List ℕ) (length : values.length = count * 6) :
    Fin count → NativeExtensionFields.BabyBear6 :=
  assemble NativeExtensionFields.babyBearBasis count values length

end

end FormalProof4FHE.HasteBoots.NativeFieldAssembly
