module
public import FormalProof4FHE.HasteBoots.CanonicalKeySwitch
@[expose] public section

namespace FormalProof4FHE.HasteBoots.PackedKeySwitchStage
open NativeBlindRotation
noncomputable section
variable {q log levels cells width : ℕ} [Fact q.Prime]

/-- Independent packing geometry for the final signed key product. -/
structure Stage (q log levels cells width : ℕ) where
  tables : PackedSumcheckExecution.Tables (ZMod q) (PBSHadamard.Factor levels) cells width
  address : Bool → Fin (2^log) → MatrixFold.Cube cells × Fin width

/-- Every digit, original key row and result is bound to its full NTT source. -/
structure Holds (psi : ZMod q) (bits : ℕ) (key : NativeKeySwitch.Key q (2^log) levels)
    (mask : Poly q (2^log)) (result : Cipher q (2^log)) (stage : Stage q log levels cells width) : Prop where
  relation : PBSHadamard.Relation stage.tables
  digits : ∀ half level, BlindRotationNTT.transform log psi (digit bits level (-mask)) =
    CanonicalKeySwitch.project stage.tables (stage.address half) (.inl (level,false))
  keys : ∀ half level, BlindRotationNTT.transform log psi (key level half) =
    CanonicalKeySwitch.project stage.tables (stage.address half) (.inl (level,true))
  result : ∀ half, BlindRotationNTT.transform log psi (result half) =
    CanonicalKeySwitch.project stage.tables (stage.address half) (.inr ())

theorem increment_of_holds (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(log+1)))
    (bits : ℕ) (key : NativeKeySwitch.Key q (2^log) levels) (mask : Poly q (2^log))
    (result : Cipher q (2^log)) (stage : Stage q log levels cells width)
    (checked : Holds psi bits key mask result stage) : result = CanonicalKeySwitch.increment bits key mask :=
  CanonicalKeySwitch.increment_of_relations psi primitive bits key mask result stage.tables stage.address
    checked.relation checked.digits checked.keys checked.result

/-- Exposes the four source failures rather than treating key-switch validity
as a certificate. In particular, relation satisfaction alone is insufficient. -/
theorem false_stage_coverage (psi : ZMod q) (bits : ℕ)
    (key : NativeKeySwitch.Key q (2^log) levels) (mask : Poly q (2^log))
    (result : Cipher q (2^log)) (stage : Stage q log levels cells width)
    (failed : ¬Holds psi bits key mask result stage) :
    ¬PBSHadamard.Relation stage.tables ∨
    (∃ half level, BlindRotationNTT.transform log psi (digit bits level (-mask)) ≠
      CanonicalKeySwitch.project stage.tables (stage.address half) (.inl (level,false))) ∨
    (∃ half level, BlindRotationNTT.transform log psi (key level half) ≠
      CanonicalKeySwitch.project stage.tables (stage.address half) (.inl (level,true))) ∨
    (∃ half, BlindRotationNTT.transform log psi (result half) ≠
      CanonicalKeySwitch.project stage.tables (stage.address half) (.inr ())) := by
  classical
  by_contra absent
  push Not at absent
  exact failed ⟨absent.1,absent.2.1,absent.2.2.1,absent.2.2.2⟩

/-- With the digit NTT links satisfied, a digit-source mismatch already
occurs at a coefficient of the supplied negative-mask decomposition. -/
theorem false_stage_coverage_of_coefficient_digits (psi : ZMod q) (bits : ℕ)
    (radixFits : 2 ^ bits ≤ q)
    (key : NativeKeySwitch.Key q (2^log) levels) (mask : Poly q (2^log))
    (result : Cipher q (2^log)) (stage : Stage q log levels cells width)
    (digits : Bool → Fin levels → Poly q (2^log))
    (digitLinks : ∀ half level, BlindRotationNTT.transform log psi (digits half level) =
      CanonicalKeySwitch.project stage.tables (stage.address half) (.inl (level,false)))
    (failed : ¬Holds psi bits key mask result stage) :
    ¬PBSHadamard.Relation stage.tables ∨
    (∃ half level index, (digits half level index).val ≠ ((-mask) index).val / (2 ^ bits) ^ level.val % (2 ^ bits)) ∨
    (∃ half level, BlindRotationNTT.transform log psi (key level half) ≠
      CanonicalKeySwitch.project stage.tables (stage.address half) (.inl (level,true))) ∨
    (∃ half, BlindRotationNTT.transform log psi (result half) ≠
      CanonicalKeySwitch.project stage.tables (stage.address half) (.inr ())) := by
  classical
  rcases false_stage_coverage psi bits key mask result stage failed with relation | digitsFail | other
  · exact Or.inl relation
  · obtain ⟨half, level, different⟩ := digitsFail
    refine Or.inr (Or.inl ⟨half, level, ?_⟩)
    by_contra missing
    push Not at missing
    have coefficients : digits half level = digit bits level (-mask) := by
      funext index
      apply ZMod.val_injective
      have small : ((-mask) index).val / (2 ^ bits) ^ level.val % (2 ^ bits) < q :=
        (Nat.mod_lt _ (by positivity)).trans_le radixFits
      simpa only [digit, ZMod.val_natCast_of_lt small] using missing index
    exact different (coefficients ▸ digitLinks half level)
  · exact Or.inr (Or.inr other)

/-- An incorrect public key-switch output has a coefficient digit
witness or a failure of one of the remaining checked constraints. -/
theorem wrong_output_coverage_of_coefficient_digits {dimension : ℕ}
    (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(log+1))) (bits : ℕ)
    (radixFits : 2 ^ bits ≤ q) (shape : dimension ≤ 2 ^ log)
    (key : NativeKeySwitch.Key q (2^log) levels)
    (acc result : Cipher q (2^log)) (stage : Stage q log levels cells width)
    (digits : Bool → Fin levels → Poly q (2^log))
    (digitLinks : ∀ half level, BlindRotationNTT.transform log psi (digits half level) =
      CanonicalKeySwitch.project stage.tables (stage.address half) (.inl (level,false)))
    (output : NativePublic.Ciphertext q dimension)
    (wrong : output ≠ NativeKeySwitch.extract shape (CanonicalKeySwitch.switch bits key acc)) :
    ¬CanonicalKeySwitch.Extraction shape acc result output ∨
    ¬PBSHadamard.Relation stage.tables ∨
    (∃ half level index, (digits half level index).val ≠ ((-(acc false)) index).val / (2 ^ bits) ^ level.val % (2 ^ bits)) ∨
    (∃ half level, BlindRotationNTT.transform log psi (key level half) ≠
      CanonicalKeySwitch.project stage.tables (stage.address half) (.inl (level,true))) ∨
    (∃ half, BlindRotationNTT.transform log psi (result half) ≠
      CanonicalKeySwitch.project stage.tables (stage.address half) (.inr ())) := by
  classical
  by_cases extraction : CanonicalKeySwitch.Extraction shape acc result output
  · right
    apply false_stage_coverage_of_coefficient_digits psi bits radixFits key (acc false) result stage digits digitLinks
    intro holds
    have product := increment_of_holds psi primitive bits key (acc false) result stage holds
    have correct := CanonicalKeySwitch.extract_of_constraints shape acc result output extraction
    exact wrong (by simpa only [CanonicalKeySwitch.switch, product] using correct)
  · exact Or.inl extraction

end
end FormalProof4FHE.HasteBoots.PackedKeySwitchStage
