module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw
@[expose] public section

/-! Exact algebraic rates for the two original Goldilocks source roles.
These rates concern linear compression only. They do not certify the native
PCS query quota or convert observation charges to attacker work. -/
namespace FormalProof4FHE.HasteBoots.ClassicalGoldLinearStoppingRate
open ClassicalGoldRoleBundle (Bundle)
open OriginalGoldLinearStoppingLaw (rate)
noncomputable section

theorem coefficients (bundle : Bundle) : rate bundle .coefficients =
    ((7 : ENNReal)/NativeFields.goldilocksModulus)^4 := by
  have width := (ClassicalGoldRoleBundle.stage_geometry bundle .coefficients).2.1
  change (ClassicalGoldRoleBundle.parameters bundle .coefficients).width.val = 4 at width
  rw [rate,width,NativeFields.goldilocks_card]
  norm_num

theorem finalCoefficients (bundle : Bundle) : rate bundle .finalCoefficients =
    ((7 : ENNReal)/NativeFields.goldilocksModulus)^4 := by
  have width := (ClassicalGoldRoleBundle.stage_geometry bundle .finalCoefficients).2.1
  change (ClassicalGoldRoleBundle.parameters bundle .finalCoefficients).width.val = 4 at width
  rw [rate,width,NativeFields.goldilocks_card]
  norm_num

theorem four_lane : ((7 : ENNReal)/NativeFields.goldilocksModulus)^4 ≤ 1/(2 : ENNReal)^240 := by
  have bound : ((7 : NNReal)/NativeFields.goldilocksModulus)^4 ≤ 1/(2 : NNReal)^240 := by
    rw [←NNReal.coe_le_coe]
    norm_num [NativeFields.goldilocksModulus]
  have castBound : (↑(((7 : NNReal)/NativeFields.goldilocksModulus)^4) : ENNReal) ≤ (↑(1/(2 : NNReal)^240 : NNReal) : ENNReal) :=
    ENNReal.coe_le_coe.mpr bound
  simpa [ENNReal.coe_div,NativeFields.goldilocksModulus] using castBound

theorem coefficients_le (bundle : Bundle) : rate bundle .coefficients ≤ 1/(2 : ENNReal)^240 := by
  rw [coefficients]
  exact four_lane

theorem finalCoefficients_le (bundle : Bundle) : rate bundle .finalCoefficients ≤ 1/(2 : ENNReal)^240 := by
  rw [finalCoefficients]
  exact four_lane

end
end FormalProof4FHE.HasteBoots.ClassicalGoldLinearStoppingRate
