module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalRandom

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalAlarm
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Reply Op)
open WhirDynamicGame (Entry Registry Realization decideReply advance)
open WhirConcreteV13Protocol (Pair Pads Command Client encode compile)
open WhirConcreteV13Profile (config)
open WhirHonestNativePublic (Trusted)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13ClassicalDomain (Raw route session outside)
open scoped Classical
noncomputable section

open WhirConcreteV13ClassicalMachine (Machine Output run)
open WhirConcreteV13ClassicalCost (work)
open WhirConcreteV13ClassicalCompiler (simulate)
open WhirConcreteV13ClassicalVisible (exception key measured)
open WhirConcreteV13ClassicalPartition (extract)
open WhirConcreteV13Key (Coins)
open WhirDynamicSecurity (experiment)
open WhirDynamicFiber (iid)
open WhirDynamicScript (dist)
open WhirPooledJoint (event risk)
variable {n : ℕ} {S : Type} (fit : n ≤ 2^64) (pads : Fin n → Pads)
    (m : Machine n S) (a : Coins) (fuel : ℕ) (s : S)

/-- The pooled proof's exceptional transcripts, tested under every
completion of the unused exterior coordinates. This test can depend
on the whole ideal tape. It need not be efficiently decidable. -/
def alarm (W : ℕ) := {x : Raw n | ∀ v : World,
  extract fit (x,v) ∈ exception fit pads m a fuel s W}

theorem transfer (W : ℕ) (b : ENNReal)
    (h : ∀ pk (g : Client n), iid dist n (event pk config (compile pads g) W) ≤ b) :
    experiment n (alarm fit pads m a fuel s W) ≤ b := by
  let E := exception fit pads m a fuel s W
  have le : (law.prod (iid dist n)) E ≤ b :=
    WhirDynamicFiber.sections law (iid dist n) E (measured fit pads m a fuel s W)
      b (fun u => h (key a u) (simulate fit (key a u) u m fuel s))
  have p := (WhirConcreteV13ClassicalPartition.split fit).measure_preimage_le E
  have sub : alarm fit pads m a fuel s W ×ˢ (Set.univ : Set World) ⊆ extract fit ⁻¹' E :=
    fun x hx => hx.1 x.2
  have q := (measure_mono sub).trans (p.trans le)
  rwa [Measure.prod_prod,measure_univ,mul_one] at q

theorem security (W : ℕ) :
    experiment n (alarm fit pads m a fuel s W) ≤ (W : ENNReal) / 2^128 := by
  by_cases hi : W ≤ 2^128
  · exact transfer fit pads m a fuel s W _ fun pk g => WhirPooledFull.joint pk config (compile pads g) fit W hi
  · have prob : IsProbabilityMeasure (experiment n) := by unfold experiment iid; infer_instance
    refine prob_le_one.trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),one_mul]
    exact_mod_cast (le_of_not_ge hi)


end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalAlarm
