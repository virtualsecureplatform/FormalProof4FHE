module
public import FormalProof4FHE.HasteBoots.CanonicalPBS
public import FormalProof4FHE.HasteBoots.PackedKeySwitchStage
public import FormalProof4FHE.HasteBoots.KeySwitchExtraction
@[expose] public section

/-! Complete coefficient-source coverage for the corrected public PBS reference.
The final packed product and public extraction use the SAME increment. This is
an arithmetic refinement, not a native verifier acceptance or security theorem. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSCoverage
open NativeBlindRotation
noncomputable section
variable {q dimension brLevels ksLevels c lanes r mc mw ec ew kc kw : ℕ}
variable {F : Type} [Field F] [Fact q.Prime]

/-- All stage packings remain independent; the final switched polynomial is
computed from the supplied increment rather than accepted as another source. -/
theorem output_of_constraints
    (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(c+lanes+1))) (embed : ZMod q →+* F)
    (brBits ksBits stride : ℕ) (shape : dimension ≤ 2^(c+lanes))
    (positive : 0 < dimension) (fits : dimension ≤ 2^r)
    (key : NativePBS.PublicKey q (2^(c+lanes)) dimension brLevels ksLevels) (input : NativePBS.Inputs q dimension)
    (tables : AccumulatorTrace.Tables q (2^(c+lanes)) (2^r)) (final increment : Cipher q (2^(c+lanes)))
    (decompositionA decompositionB : AccumulatorMatrixSoundness.Table F (2^lanes) c r)
    (stages : Fin dimension → PackedBlindRotationTrace.Stages q (c+lanes) brLevels mc mw ec ew)
    (keyStage : PackedKeySwitchStage.Stage q (c+lanes) ksLevels kc kw)
    (output : NativePublic.Ciphertext q dimension)
    (arithmetic : AccumulatorEndpointSoundness.FullHolds (PackedAccumulatorTrace.sources embed
      (CanonicalPBS.rounds positive fits) tables
      (NativePBS.initial (NativePublic.frontend (n := 2^(c+lanes)) stride input.1 input.2)) final decompositionA decompositionB))
    (multiplication : PackedBlindRotationTrace.AllHolds psi brBits (CanonicalPBS.rounds positive fits) tables
      (fun i => (key.blind i,(NativePublic.frontend (n := 2^(c+lanes)) stride input.1 input.2).rotations i)) stages)
    (switched : PackedKeySwitchStage.Holds psi ksBits key.switching ((NativePBS.bias final) false) increment keyStage)
    (extracted : PBSHadamard.Relation (KeySwitchExtraction.tables (c := c) (lanes := lanes)
      positive (NativePBS.bias final) increment output)) :
    output = CanonicalPBS.evaluate brBits ksBits stride shape key input := by
  have product := PackedKeySwitchStage.increment_of_holds psi primitive ksBits key.switching
    ((NativePBS.bias final) false) increment keyStage switched
  have extraction := KeySwitchExtraction.extraction_of_relation (c := c) (lanes := lanes)
    shape positive (NativePBS.bias final) increment output extracted
  let trace : CanonicalKeySwitch.Trace q (2^(c+lanes)) :=
    ⟨increment,NativeKeySwitch.initial (NativePBS.bias final)+increment⟩
  have valid := CanonicalKeySwitch.valid_of_extraction ksBits key.switching shape (NativePBS.bias final)
    trace output product rfl extraction
  exact CanonicalPBS.relation_output brBits ksBits stride shape key input output _
    (CanonicalPBS.relation_of_packed psi primitive embed brBits ksBits stride shape positive fits
      key input tables final decompositionA decompositionB stages arithmetic multiplication trace output valid)

theorem wrong_output_coverage
    (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(c+lanes+1))) (embed : ZMod q →+* F)
    (brBits ksBits stride : ℕ) (shape : dimension ≤ 2^(c+lanes))
    (positive : 0 < dimension) (fits : dimension ≤ 2^r)
    (key : NativePBS.PublicKey q (2^(c+lanes)) dimension brLevels ksLevels) (input : NativePBS.Inputs q dimension)
    (tables : AccumulatorTrace.Tables q (2^(c+lanes)) (2^r)) (final increment : Cipher q (2^(c+lanes)))
    (decompositionA decompositionB : AccumulatorMatrixSoundness.Table F (2^lanes) c r)
    (stages : Fin dimension → PackedBlindRotationTrace.Stages q (c+lanes) brLevels mc mw ec ew)
    (keyStage : PackedKeySwitchStage.Stage q (c+lanes) ksLevels kc kw)
    (output : NativePublic.Ciphertext q dimension)
    (wrong : output ≠ CanonicalPBS.evaluate brBits ksBits stride shape key input) :
    ¬(AccumulatorEndpointSoundness.FullHolds (PackedAccumulatorTrace.sources embed
      (CanonicalPBS.rounds positive fits) tables
      (NativePBS.initial (NativePublic.frontend (n := 2^(c+lanes)) stride input.1 input.2)) final decompositionA decompositionB)) ∨
    ¬(PackedBlindRotationTrace.AllHolds psi brBits (CanonicalPBS.rounds positive fits) tables
      (fun i => (key.blind i,(NativePublic.frontend (n := 2^(c+lanes)) stride input.1 input.2).rotations i)) stages) ∨
    ¬(PackedKeySwitchStage.Holds psi ksBits key.switching ((NativePBS.bias final) false) increment keyStage) ∨
    ¬(PBSHadamard.Relation (KeySwitchExtraction.tables (c := c) (lanes := lanes)
      positive (NativePBS.bias final) increment output)) := by
  classical
  by_contra absent
  push Not at absent
  exact wrong (output_of_constraints psi primitive embed brBits ksBits stride shape positive fits
    key input tables final increment decompositionA decompositionB stages keyStage output
    absent.1 absent.2.1 absent.2.2.1 absent.2.2.2)

/-- When blind rotation, extraction, and the other final product
constraints hold, a wrong full PBS output exposes a coefficient digit
mismatch in the canonical negative-mask decomposition. -/
theorem wrong_output_final_digit
    (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(c+lanes+1))) (embed : ZMod q →+* F)
    (brBits ksBits stride : ℕ) (shape : dimension ≤ 2^(c+lanes))
    (positive : 0 < dimension) (fits : dimension ≤ 2^r)
    (key : NativePBS.PublicKey q (2^(c+lanes)) dimension brLevels ksLevels) (input : NativePBS.Inputs q dimension)
    (tables : AccumulatorTrace.Tables q (2^(c+lanes)) (2^r)) (final increment : Cipher q (2^(c+lanes)))
    (decompositionA decompositionB : AccumulatorMatrixSoundness.Table F (2^lanes) c r)
    (stages : Fin dimension → PackedBlindRotationTrace.Stages q (c+lanes) brLevels mc mw ec ew)
    (keyStage : PackedKeySwitchStage.Stage q (c+lanes) ksLevels kc kw)
    (output : NativePublic.Ciphertext q dimension)
    (radixFits : 2 ^ ksBits ≤ q)
    (digits : Bool → Fin ksLevels → Poly q (2 ^ (c + lanes)))
    (digitLinks : ∀ half level, BlindRotationNTT.transform (c + lanes) psi (digits half level) =
      CanonicalKeySwitch.project keyStage.tables (keyStage.address half) (.inl (level, false)))
    (arithmetic : AccumulatorEndpointSoundness.FullHolds (PackedAccumulatorTrace.sources embed
      (CanonicalPBS.rounds positive fits) tables
      (NativePBS.initial (NativePublic.frontend (n := 2^(c+lanes)) stride input.1 input.2)) final decompositionA decompositionB))
    (multiplication : PackedBlindRotationTrace.AllHolds psi brBits (CanonicalPBS.rounds positive fits) tables
      (fun i => (key.blind i,(NativePublic.frontend (n := 2^(c+lanes)) stride input.1 input.2).rotations i)) stages)
    (relation : PBSHadamard.Relation keyStage.tables)
    (keys : ∀ half level, BlindRotationNTT.transform (c + lanes) psi (key.switching level half) =
      CanonicalKeySwitch.project keyStage.tables (keyStage.address half) (.inl (level, true)))
    (result : ∀ half, BlindRotationNTT.transform (c + lanes) psi (increment half) =
      CanonicalKeySwitch.project keyStage.tables (keyStage.address half) (.inr ()))
    (extracted : PBSHadamard.Relation (KeySwitchExtraction.tables (c := c) (lanes := lanes)
      positive (NativePBS.bias final) increment output))
    (wrong : output ≠ CanonicalPBS.evaluate brBits ksBits stride shape key input) :
    ∃ half level index, (digits half level index).val ≠
      ((-((NativePBS.bias final) false)) index).val / (2 ^ ksBits) ^ level.val % (2 ^ ksBits) := by
  have failed : ¬PackedKeySwitchStage.Holds psi ksBits key.switching ((NativePBS.bias final) false) increment keyStage :=
    fun valid => wrong (output_of_constraints psi primitive embed brBits ksBits stride shape positive fits
      key input tables final increment decompositionA decompositionB stages keyStage output
      arithmetic multiplication valid extracted)
  rcases PackedKeySwitchStage.false_stage_coverage_of_coefficient_digits psi ksBits radixFits
    key.switching ((NativePBS.bias final) false) increment keyStage digits digitLinks failed with
    failedRelation | digit | ⟨half, level, wrongKey⟩ | ⟨half, wrongResult⟩
  · exact (failedRelation relation).elim
  · exact digit
  · exact (wrongKey (keys half level)).elim
  · exact (wrongResult (result half)).elim

/-- Once the accumulator equals the public blind rotation, the final
digit classification needs only the key-switch and extraction relations. -/
theorem wrong_output_final_digit_of_endpoint
    (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(c+lanes+1)))
    (brBits ksBits stride : ℕ) (shape : dimension ≤ 2^(c+lanes)) (positive : 0 < dimension)
    (key : NativePBS.PublicKey q (2^(c+lanes)) dimension brLevels ksLevels) (input : NativePBS.Inputs q dimension)
    (final increment : Cipher q (2^(c+lanes)))
    (endpoint : let front := NativePublic.frontend (n := 2^(c+lanes)) stride input.1 input.2
      final = run brBits (NativePBS.controls key front) (NativePBS.initial front))
    (keyStage : PackedKeySwitchStage.Stage q (c+lanes) ksLevels kc kw)
    (output : NativePublic.Ciphertext q dimension)
    (radixFits : 2 ^ ksBits ≤ q)
    (digits : Bool → Fin ksLevels → Poly q (2 ^ (c + lanes)))
    (digitLinks : ∀ half level, BlindRotationNTT.transform (c + lanes) psi (digits half level) =
      CanonicalKeySwitch.project keyStage.tables (keyStage.address half) (.inl (level, false)))
    (relation : PBSHadamard.Relation keyStage.tables)
    (keys : ∀ half level, BlindRotationNTT.transform (c + lanes) psi (key.switching level half) =
      CanonicalKeySwitch.project keyStage.tables (keyStage.address half) (.inl (level, true)))
    (result : ∀ half, BlindRotationNTT.transform (c + lanes) psi (increment half) =
      CanonicalKeySwitch.project keyStage.tables (keyStage.address half) (.inr ()))
    (extracted : PBSHadamard.Relation (KeySwitchExtraction.tables (c := c) (lanes := lanes)
      positive (NativePBS.bias final) increment output))
    (wrong : output ≠ CanonicalPBS.evaluate brBits ksBits stride shape key input) :
    ∃ half level index, (digits half level index).val ≠
      ((-((NativePBS.bias final) false)) index).val / (2 ^ ksBits) ^ level.val % (2 ^ ksBits) := by
  have failed : ¬PackedKeySwitchStage.Holds psi ksBits key.switching ((NativePBS.bias final) false) increment keyStage := by
    intro switched
    have product := PackedKeySwitchStage.increment_of_holds psi primitive ksBits key.switching
      ((NativePBS.bias final) false) increment keyStage switched
    have extraction := KeySwitchExtraction.extraction_of_relation (c := c) (lanes := lanes)
      shape positive (NativePBS.bias final) increment output extracted
    let trace : CanonicalKeySwitch.Trace q (2^(c+lanes)) :=
      ⟨increment, NativeKeySwitch.initial (NativePBS.bias final) + increment⟩
    have valid := CanonicalKeySwitch.valid_of_extraction ksBits key.switching shape (NativePBS.bias final)
      trace output product rfl extraction
    have outputEq := CanonicalKeySwitch.valid_output ksBits key.switching shape (NativePBS.bias final) trace output valid
    rw [endpoint] at outputEq
    exact wrong outputEq
  rcases PackedKeySwitchStage.false_stage_coverage_of_coefficient_digits psi ksBits radixFits
    key.switching ((NativePBS.bias final) false) increment keyStage digits digitLinks failed with
    failedRelation | digit | ⟨half, level, wrongKey⟩ | ⟨half, wrongResult⟩
  · exact (failedRelation relation).elim
  · exact digit
  · exact (wrongKey (keys half level)).elim
  · exact (wrongResult (result half)).elim

end
end FormalProof4FHE.HasteBoots.PackedPBSCoverage
