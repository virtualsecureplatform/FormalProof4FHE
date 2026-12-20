module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRisk
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedPrice
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMinePrelude

@[expose] public section
/-! Reserve scalar risk for two adaptive histories and reuse the main nonce guarantee. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskPrice
open WhirHonestCompleteClear (risk)
open WhirHonestCompletionPrice (nine)
open WhirHonestScalarLoss (loss)
open WhirParameters (goldExt4Size)
open WhirHonestCompleteJoint (Range calls candidates)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryBounds (sampling)
noncomputable section

open WhirHonestNativePairedPrice (extra)

def reserve := WhirHonestNativeMaskRisk.risk 9 (2^48) 11

theorem remaining :
    reserve ≤ ((2^48 + 65866 : ℕ) : ENNReal) * (1 / 2^183) +
      ((2^48 + 65866 : ℕ) : ENNReal) * (1 / (goldExt4Size : ENNReal)) +
      ((2^48 : ℕ) : ENNReal) * (1 / 2^183) := by
  have size : WhirHonestDrawRisk.limit 9 (2^48) 11 = 2^48 + 65866 := by decide
  unfold reserve WhirHonestNativeMaskRisk.risk WhirHonestDrawSearch.risk
  rw [size]
  exact add_le_add (add_le_add (mul_le_mul' le_rfl (nine 9 le_rfl)) le_rfl)
    (mul_le_mul' le_rfl (nine 9 le_rfl))

/-- Leave room for registration failure in the same 128-bit budget. -/
def onlineLimit : ENNReal := 1023 / 2^138

theorem setupMargin : 1 / 2^460 + onlineLimit ≤ 1 / 2^128 := by
  unfold onlineLimit
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat]
  rw [show (460 : ℕ) = 230 + 230 from rfl,pow_add]
  norm_num

theorem onlineLimit_le : onlineLimit ≤ 1 / 2^128 :=
  (le_add_self).trans setupMargin

theorem numericTight (q e : ℕ) (hq : q ≤ 2^47) (he : q * e ≤ 2^127) :
    (risk 9 (2^46) + (WhirHonestRetryRisk.risk q 1 e + (q : ENNReal) * loss 9)) +
    extra + reserve ≤ onlineLimit := by
  have reciprocal : WhirHonestRetryRisk.risk q 1 e ≤ ((2^127 : ℕ) : ENNReal) / goldExt4Size := by
    rw [WhirHonestRetryRisk.risk,Nat.cast_one,one_mul,← mul_div_assoc,← Nat.cast_mul]
    gcongr
  have draw : (q : ENNReal) * loss 9 ≤ ((2^47 : ℕ) : ENNReal) * (1/2^183) :=
    mul_le_mul' (Nat.cast_le.mpr hq) (nine 9 le_rfl)
  have main (m : ℕ) : risk 9 m ≤ (m : ENNReal) * (1 / 2^183) +
      (m : ENNReal) * ((2^20 : ℕ) / (goldExt4Size : ENNReal)) :=
    add_le_add (mul_le_mul' le_rfl (nine 9 le_rfl)) le_rfl
  unfold extra onlineLimit
  refine (add_le_add (add_le_add (add_le_add (main _) (add_le_add reciprocal draw))
    (add_le_add le_rfl (add_le_add (main _) (add_le_add (main _) le_rfl)))) remaining).trans ?_
  have nz : 0 < goldExt4Size := by decide +kernel
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  rw [show (468 : ℕ) = 234 + 234 from rfl,pow_add]
  norm_num [goldExt4Size,WhirParameters.goldilocksPrime]

theorem numeric (q e : ℕ) (hq : q ≤ 2^47) (he : q * e ≤ 2^127) :
    (risk 9 (2^46) + (WhirHonestRetryRisk.risk q 1 e + (q : ENNReal) * loss 9)) +
    extra + reserve ≤ 1 / 2^128 :=
  (numericTight q e hq he).trans onlineLimit_le

theorem totalTight (p : WhirHonestDecoderPublic.Plan) (r : WhirHonestStreamDesign.Request)
    (ok : r.table.ready = true) (l : WhirHonestLayout.Layout)
    (h : Range p r ok l) (fuel : p.base.fuel = 9) :
    (risk 9 (2^46) + sampling (base r ok) r.layout) + extra + reserve ≤ onlineLimit := by
  unfold sampling
  rw [h.same,fuel]
  exact numericTight (calls r ok) (candidates r ok) h.charge h.space

theorem total (p : WhirHonestDecoderPublic.Plan) (r : WhirHonestStreamDesign.Request)
    (ok : r.table.ready = true) (l : WhirHonestLayout.Layout)
    (h : Range p r ok l) (fuel : p.base.fuel = 9) :
    (risk 9 (2^46) + sampling (base r ok) r.layout) + extra + reserve ≤ 1 / 2^128 :=
  (totalTight p r ok l h fuel).trans onlineLimit_le
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskPrice
