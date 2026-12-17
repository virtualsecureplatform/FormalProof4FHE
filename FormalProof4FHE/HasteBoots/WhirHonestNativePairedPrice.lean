module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMinePrelude

@[expose] public section
/-! Account for one common nonce exception across both adaptive main histories. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePairedPrice
open WhirHonestCompleteClear (risk)
open WhirHonestCompletionPrice (nine)
open WhirHonestScalarLoss (loss)
open WhirParameters (goldExt4Size)
open WhirHonestCompleteJoint (Range calls candidates)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryBounds (sampling)
noncomputable section

def extra : ENNReal := 1 / 2^468 + (risk 9 (2^47) + (risk 9 (2^47) + 15 / 2^133))

theorem numeric (q e : ℕ) (hq : q ≤ 2^47) (he : q * e ≤ 2^127) :
    (risk 9 (2^46) + (WhirHonestRetryRisk.risk q 1 e + (q : ENNReal) * loss 9)) +
    extra ≤ 1 / 2^128 := by
  have reciprocal : WhirHonestRetryRisk.risk q 1 e ≤ ((2^127 : ℕ) : ENNReal) / goldExt4Size := by
    rw [WhirHonestRetryRisk.risk,Nat.cast_one,one_mul,← mul_div_assoc,← Nat.cast_mul]
    gcongr
  have draw : (q : ENNReal) * loss 9 ≤ ((2^47 : ℕ) : ENNReal) * (1/2^183) :=
    mul_le_mul' (Nat.cast_le.mpr hq) (nine 9 le_rfl)
  have main (m : ℕ) : risk 9 m ≤ (m : ENNReal) * (1 / 2^183) +
      (m : ENNReal) * ((2^20 : ℕ) / (goldExt4Size : ENNReal)) :=
    add_le_add (mul_le_mul' le_rfl (nine 9 le_rfl)) le_rfl
  unfold extra
  refine (add_le_add (add_le_add (main _) (add_le_add reciprocal draw))
    (add_le_add le_rfl (add_le_add (main _) (add_le_add (main _) le_rfl)))).trans ?_
  have nz : 0 < goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (468 : ℕ) = 234 + 234 from rfl,pow_add]
  norm_num [goldExt4Size,WhirParameters.goldilocksPrime]

theorem total (p : WhirHonestDecoderPublic.Plan) (r : WhirHonestStreamDesign.Request)
    (ok : r.table.ready = true) (l : WhirHonestLayout.Layout)
    (h : Range p r ok l) (fuel : p.base.fuel = 9) :
    (risk 9 (2^46) + sampling (base r ok) r.layout) + extra ≤ 1 / 2^128 := by
  unfold sampling
  rw [h.same,fuel]
  exact numeric (calls r ok) (candidates r ok) h.charge h.space
end
end FormalProof4FHE.HasteBoots.WhirHonestNativePairedPrice
