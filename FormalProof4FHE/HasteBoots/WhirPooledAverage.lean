module
public import FormalProof4FHE.HasteBoots.WhirPooledWitness

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledAverage

open MeasureTheory InputIndexedOracle
open WhirPooledWitness (Scan Covers)
open WhirPooledTrial (mass)
open WhirPooledExpected (rate)
open WhirHonestStreamProfile (Profile)
noncomputable section

def unitCost : ENNReal := 1 / 2^133
def unitRate : ENNReal := 23 * unitCost

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def mean (μ : Measure X) (D : X → ℕ) := ∫⁻ x, (D x : ENNReal) ∂μ

theorem mono (μ : Measure X) {D F : X → ℕ} (h : ∀ x, D x ≤ F x) :
    mean μ D ≤ mean μ F := lintegral_mono fun x => Nat.cast_le.mpr (h x)

theorem plus (μ : Measure X) [IsProbabilityMeasure μ] (D : X → ℕ) (k : ℕ) :
    mean μ (fun x => k + D x) = (k : ENNReal) + mean μ D := by
  simp only [mean,Nat.cast_add]
  rw [lintegral_add_left measurable_const]
  simp

theorem sections (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (X × Y)) (D : X × Y → ℕ) (m : MeasurableSet E) (md : Measurable D)
    (b r : ENNReal)
    (h : ∀ x, ν {y | (x,y) ∈ E} ≤ b + mean ν (fun y => D (x,y)) * r) :
    (μ.prod ν) E ≤ b + mean (μ.prod ν) D * r := by
  rw [Measure.prod_apply m]
  refine (lintegral_mono (g := fun x => b +
    mean ν (fun y => D (x,y)) * r) h).trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const]
  have mf : Measurable (fun p => (D p : ENNReal)) := by fun_prop
  unfold mean
  rw [lintegral_mul_const _ (mf.lintegral_prod_right' (ν := ν)),lintegral_prod _ mf.aemeasurable]
  simp

theorem trialRate (g : ℕ) (h : g = 17 ∨ g = 18) : rate g ≤ 8 * unitCost := by
  have le := WhirHonestWorkScale.trials 1 g h
  rw [WhirHonestWorkTrials.price,WhirHonestWorkWeighted.effective,Nat.cast_one,one_mul,one_mul] at le
  refine (le_mul_of_one_le_left bot_le (show (1 : ENNReal) ≤ 81/80 by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num)).trans
      (le.trans ?_)
  unfold unitCost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

theorem residual (n : ℕ) (h : n ≤ 2^22) :
    WhirHonestWindowBridge.directBudget (2^49) (2^49) n +
      WhirHonestWorkRecovery.overhead (2^49) ≤ 13 * unitCost := by
  refine (WhirHonestWorkPrice.residual _ _ h (by decide) (by decide)).trans ?_
  refine (add_le_add le_rfl (min_le_left _ _)).trans ?_
  unfold WhirSeedPrefix.risk unitCost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

theorem online (r : Profile) (parse : Input → Option WhirPbsCase.Request)
    (size : r.n ≤ 2^22) (p : Scan r) (D : World → ℕ) (hit : World → Prop)
    (sim : ∀ w, Covers r parse p w (D w) (hit w))
    (md : Measurable D) (fits : ∀ w, D w ≤ 2^48) :
    law {w | hit w} ≤ 13 * unitCost + mean law D * unitRate := by
  refine (WhirPooledWitness.bounded r parse p D hit sim (2^49) md (by decide)
    (fun w => by have := fits w; omega)).trans ?_
  unfold WhirPooledRanked.risk
  rw [← add_assoc]
  refine add_le_add (residual _ size) ?_
  have eq : mass law (fun w => 2 * D w) = mean law D * 2 := by
    unfold mass mean
    simp only [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2 : ENNReal)]
    rw [lintegral_mul_const _ (by fun_prop)]
  rw [eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine (mul_le_mul_of_nonneg_left (trialRate _ (by split <;> simp)) bot_le).trans ?_
  rw [← mul_assoc,unitRate]
  exact mul_le_mul_of_nonneg_right (by norm_num) bot_le

end
end FormalProof4FHE.HasteBoots.WhirPooledAverage
