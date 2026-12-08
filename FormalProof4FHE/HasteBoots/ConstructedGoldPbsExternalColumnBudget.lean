module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalColumnCoins
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalTransmission
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open InputIndexedOracle (World law)
open PrivateCoinReplay (Tape)
open MeasureTheory
noncomputable section

/-- The four opening multiplicities in the existing arithmetic ledger are
300, 32, 112 and 13. A selector has to earn this count from the real trace.
The remaining allowance includes every event outside the selected fresh misses. -/
theorem first_uncovered_column_budget {M Symbol : Type} [DecidableEq Symbol] (bundle : Bundle)
    (setup : OracleProgram.Program (Deployment M)) (a : Machine) (comparison : ConstructedGoldPbsMachineHistory.Adversary M)
    (tick fuel : ℕ → ℕ) (choose : ℕ → ExternalPacket → Option (ColumnOpportunity Symbol))
    (rest : Set (Tape × World)) :
    let μ := comparison.coins.prod law
    let W := expectedServiceWork bundle setup a μ
    let packet := fun i (e : Tape × World) => (primitivePrefix bundle setup a e.1 (tick i) (fuel i) e.2).run
    {e | firstUncovered bundle setup a comparison e} ⊆ {e | ∃ i, selectedMiss (choose i) (packet i e) e.2} ∪ rest →
    (∑' i, μ {e | (choose i (packet i e)).isSome}) ≤ (300+32+112+13 : ENNReal)*W →
    (2 : ENNReal)^128 * μ rest ≤ (3967/8192 : ENNReal)*W →
    (2 : ENNReal)^128 * μ {e | firstUncovered bundle setup a comparison e} ≤ (553/1024 : ENNReal)*W := by
  intro μ W packet cover count restBound
  apply (mul_le_mul_of_nonneg_left ((measure_mono cover).trans (measure_union_le _ _)) (by positivity)).trans
  rw [mul_add]
  have cols := (selected_columns_product_lifetime bundle setup a comparison.coins tick fuel choose).trans
    (mul_le_mul' le_rfl count)
  apply (add_le_add (mul_le_mul' le_rfl cols) restBound).trans
  rw [←mul_assoc,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
