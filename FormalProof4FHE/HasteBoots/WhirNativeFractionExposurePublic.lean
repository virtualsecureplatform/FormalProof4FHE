module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExposureCombine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionExposurePublic
open InputIndexedOracle MeasureTheory
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirDynamicScript (Salt Slot Bank Reply coins banks dist)
open WhirDynamicGame (Realization)
open WhirDynamicFiber (iid)
open WhirPooledAverage (mean)
open scoped Classical
noncomputable section

variable {n : ℕ}

open WhirNativeFractionActivationGame (Schedule Outcome Hazard View assess scan alert alarm)
variable (u : World) (z : Realization n) (i : Fin n)

open WhirConcreteV13ClassicalDomain (Raw outside session)
open WhirConcreteV13ClassicalPartition (extract split)
open WhirConcreteV13ClassicalVisible (key)
open WhirConcreteV13Setup (setup keyRoots trusted)
open WhirConcreteV13Key (Coins)
open WhirMultiDomains (tapes)
open WhirDynamicSecurity (experiment)
open WhirHonestNativePublic (Trusted)
open WhirNativeFractionActivationGuard (safe)
open WhirNativeFractionExposureAllocation (price)
open WhirNativeFractionExposureCombine (combine)
open WhirNativeFractionExposureFirst (within)
open WhirNativeFractionActivationPublic (watch visible fault)
variable (fit : n ≤ 2^64) (a : Coins) (g : Trusted → Schedule n) (W : ℕ)
    (r : ENNReal)

theorem rate (lo : 1 / 2^256 ≤ r) (limits : ∀ t, within r (g t)) :
    (law.prod (iid dist n)) (watch a g W) ≤ price n (W/2) r :=
  WhirDynamicFiber.sections law _ _ (visible a g W) _
    (fun v => combine v (g (key a v)) (W/2) r lo (limits _))

theorem bound (lo : 1 / 2^256 ≤ r) (limits : ∀ t, within r (g t)) :
    experiment n (fault fit a g W) ≤ price n (W/2) r := by
  have sub : fault fit a g W ×ˢ (Set.univ : Set World) ⊆ extract fit ⁻¹' watch a g W := by
    rintro ⟨x,v⟩ ⟨bad,_⟩
    change ∃ i, alert (outside fit v x.2) (session fit x) i
      (g (key a (outside fit v x.2))) (W/2)
    have eq : key a (outside fit v x.2) = key a x.2 :=
      congrArg (setup a) (WhirConcreteV13ClassicalDomain.keyTape fit v x.2)
    rw [eq]
    by_contra no
    exact bad v (fun i _ hit => no ⟨i,hit⟩)
  have le := (measure_mono sub).trans
    (((split fit).measure_preimage (visible a g W).nullMeasurableSet).le.trans (rate a g W r lo limits))
  rwa [Measure.prod_prod,measure_univ,mul_one] at le
theorem generic :
    experiment n (fault fit a g W) ≤ price n (W/2) (1/2^128) :=
  bound fit a g W (1/2^128) (by
    have le : (2:ENNReal)^128 ≤ 2^256 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact ENNReal.div_le_div_left le _) (fun _ => WhirNativeFractionExposureFirst.usual _)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionExposurePublic
