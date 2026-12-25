module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationRead

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionActivationPublic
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
open WhirNativeFractionActivationRisk (exposure measured combine)

variable (fit : n ≤ 2^64) (a : Coins) (g : Trusted → Schedule n) (W : ℕ)

def watch : Set (World × Realization n) :=
  {p | p ∈ alarm (g (key a p.1)) (W/2)}

theorem visible : MeasurableSet (watch a g W) := by
  have roots : Seen (fun p : World × Realization n => keyRoots a (tapes p.1).1) :=
    fun r => measurable_fst (WhirMultiDomains.shared.measurable.fst
      (WhirConcreteV13Setup.visible a r))
  exact branch roots (fun r p => p ∈ alarm (g (trusted a r)) (W/2))
    (fun r => measured (g (trusted a r)) (W/2))

theorem rate :
    (law.prod (iid dist n)) (watch a g W) ≤ exposure n (W/2) :=
  WhirDynamicFiber.sections law _ _ (visible a g W) _
    (fun v => combine v (g (key a v)) (W/2))

def covered (x : Raw n) (v : World) :=
  safe (outside fit v x.2) (session fit x) (fun _ => True) (g (key a x.2)) (W/2)

def fault := {x : Raw n | ∀ v : World, ¬ covered fit a g W x v}

theorem bound : experiment n (fault fit a g W) ≤ exposure n (W/2) := by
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
    (((split fit).measure_preimage (visible a g W).nullMeasurableSet).le.trans (rate a g W))
  rwa [Measure.prod_prod,measure_univ,mul_one] at le

theorem security : experiment n (fault fit a g W) ≤ (W : ENNReal) / 2^128 :=
  (bound fit a g W).trans ((WhirNativeFractionActivationTransfer.space fit _).trans
    (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_div_le W 2)) _))

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionActivationPublic
