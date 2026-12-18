module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalRandom

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalAdvice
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

open WhirConcreteV13ClassicalMachine (run resume)
open WhirConcreteV13ClassicalRandom (Family output failure ideal security)
open WhirConcreteV13ClassicalVisible (key)
open WhirConcreteV13ClassicalCost (work)
open WhirConcreteV13ClassicalResources (time)
variable {n : ℕ} {Ω S : Type} (fit : n ≤ 2^64) (F : Family n Ω S)

/-- Resume the same machine. The split point is arbitrary and can be
chosen after seeing the execution. -/
def online (x : Ω × Raw n) (p q : ℕ) :=
  let pre := output fit F x p
  run (key (F.key x.1) x.2.2) (F.pads x.1) (session fit x.2) x.2.2
    (F.code x.1) q pre.state pre.registry

theorem phases (x : Ω × Raw n) (p q : ℕ) :
    let a := output fit F x p
    let b := online fit F x p q
    let c := output fit F x (p+q)
    (c.bad ↔ a.bad ∨ b.bad) ∧ work c.trace = work a.trace + work b.trace ∧
      time c.trace = time a.trace + time b.trace := by
  dsimp only [output,online,WhirConcreteV13ClassicalIdeal.play]
  rw [resume]
  exact ⟨Iff.rfl,WhirConcreteV13ClassicalCost.add _ _ _,
    WhirConcreteV13ClassicalResources.composed _ _⟩

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

def twoPhase (P Q : ℕ) := {x : Ω × Raw n | ∃ p q,
    let a := output fit F x p
    let b := online fit F x p q
    (a.bad ∨ b.bad) ∧ work a.trace ≤ P ∧ work b.trace ≤ Q}

theorem preprocessing (P Q : ℕ) :
    ideal μ n (twoPhase fit F P Q) ≤ ((P + Q : ℕ) : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans (security fit F μ (P+Q))
  rintro x ⟨p,q,h,le,le'⟩
  have eq := phases fit F x p q
  exact ⟨p+q,eq.1.mpr h,eq.2.1.trans_le (Nat.add_le_add le le')⟩

private theorem selection {X : Type} [MeasurableSpace X] (ρ : Measure X)
    {K : ℕ} (E : Fin K → Set X) (select : X → Fin K) (b : ENNReal)
    (h : ∀ i, ρ (E i) ≤ b) :
    ρ {x | x ∈ E (select x)} ≤ (K : ENNReal) * b := by
  have sub : {x | x ∈ E (select x)} ⊆ ⋃ i, E i :=
    fun x h => Set.mem_iUnion.mpr ⟨select x,h⟩
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- Uncharged advice correlated with the oracle or salts can select any
of K strategies. This separate bound pays the number of possible choices.
No measurability or computational restriction on the selector is needed. -/
theorem leakage {K : ℕ} (family : Fin K → Family n Ω S)
    (select : Ω × Raw n → Fin K) (W : ℕ) :
    ideal μ n {x | x ∈ failure fit (family (select x)) W} ≤
      (K : ENNReal) * ((W : ENNReal) / 2^128) := by
  exact selection (ideal μ n) (fun i => failure fit (family i) W) select _
    (fun i => security fit (family i) μ W)

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalAdvice
