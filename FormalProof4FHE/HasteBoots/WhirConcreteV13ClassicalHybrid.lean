module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalAlarm
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalAdvice

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalHybrid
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

open WhirConcreteV13ClassicalRandom (Family output ideal mix)
open WhirConcreteV13ClassicalAlarm (alarm)
open WhirConcreteV13ClassicalCost (work total attempts)
open WhirHonestStreamPrice (cap)
open WhirDynamicFiber (iid)
open WhirDynamicScript (coins)

abbrev Seed (Ω : Type) (n : ℕ) := Ω × (Fin n → Salt)

variable {Ω S : Type} {n : ℕ}

def plug (H : World) (x : Seed Ω n) : Ω × Raw n := (x.1,x.2,H)

variable (fit : n ≤ 2^64) (F : Family n Ω S)

def audit (T W : ℕ) := {x : Ω × Raw n |
  x.2 ∈ alarm fit (F.pads x.1) (F.code x.1) (F.key x.1) T (F.initial x.1) W}

def violation (H : World) (T : ℕ) :=
  {x : Seed Ω n | (output fit F (plug H x) T).bad}

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

def pool (n : ℕ) := μ.prod (iid coins n)

theorem reference (T W : ℕ) :
    ideal μ n (audit fit F T W) ≤ (W : ENNReal) / 2^128 :=
  mix μ (fun r => alarm fit (F.pads r) (F.code r) (F.key r) T (F.initial r) W) _
    (fun r => WhirConcreteV13ClassicalAlarm.security fit (F.pads r) (F.code r)
      (F.key r) T (F.initial r) W)

variable (ν : Measure (Seed Ω n)) (H : World)

/-- One-sided hash instantiation hypothesis on the pooled transcript
alarm. No indistinguishability of a public function from a ROM is asserted. -/
def HashBound (T W : ℕ) (δ : ENNReal) :=
  pool μ n (plug H ⁻¹' audit fit F T W) ≤ ideal μ n (audit fit F T W) + δ

/-- The sampler only needs to fool this fixed-hash execution test. -/
def SamplerBound (T : ℕ) (δ : ENNReal) :=
  ν (violation fit F H T) ≤ pool μ n (violation fit F H T) + δ

omit [IsProbabilityMeasure μ] in
theorem coupling (T : ℕ) (δ : ENNReal)
    (κ : Measure (Seed Ω n × Seed Ω n))
    (fst : MeasurePreserving Prod.fst κ ν)
    (snd : MeasurePreserving Prod.snd κ (pool μ n))
    (diff : κ {x | x.1 ≠ x.2} ≤ δ) : SamplerBound fit F μ ν H T δ := by
  let E := violation fit F H T
  have m : MeasurableSet E := (Set.to_countable E).measurableSet
  change ν E ≤ pool μ n E + δ
  rw [← fst.measure_preimage m.nullMeasurableSet,← snd.measure_preimage m.nullMeasurableSet]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl diff))
  intro x hx
  by_cases e : x.1 = x.2
  · exact Or.inl (show x.2 ∈ E from e ▸ (show x.1 ∈ E from hx))
  · exact Or.inr e

theorem endToEnd (T W : ℕ) (δH δR : ENNReal)
    (budget : ∀ x, work (output fit F (plug H x) T).trace ≤ W)
    (hash : HashBound fit F μ H T W δH)
    (rng : SamplerBound fit F μ ν H T δR) :
    ν (violation fit F H T) ≤ (W : ENNReal) / 2^128 + δH + δR := by
  have sub : violation fit F H T ⊆ plug H ⁻¹' audit fit F T W := by
    intro x bad v
    exact WhirConcreteV13ClassicalIdeal.reduction fit (F.pads x.1) (F.code x.1)
      (F.key x.1) T (F.initial x.1) W (plug H x).2 v ⟨T,le_rfl,bad,budget x⟩
  exact LE.le.trans rng (add_le_add ((measure_mono sub).trans (LE.le.trans hash
    (add_le_add (reference fit F μ T W) le_rfl))) le_rfl)

theorem bounded (T A : ℕ) (δH δR : ENNReal)
    (limit : ∀ x, total attempts (output fit F (plug H x) T).trace ≤ A)
    (hash : HashBound fit F μ H T (2*T + cap*A) δH)
    (rng : SamplerBound fit F μ ν H T δR) :
    ν (violation fit F H T) ≤ ((2*T + cap*A : ℕ) : ENNReal) / 2^128 + δH + δR := by
  refine endToEnd fit F μ ν H T _ δH δR ?_ hash rng
  intro x
  exact (WhirConcreteV13ClassicalResources.clock
    (WhirConcreteV13ClassicalVisible.key (F.key x.1) H) (F.pads x.1)
    (session fit (plug H x).2) (fun _ => none) H (F.code x.1) T (F.initial x.1)).1.trans
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (limit x)))

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalHybrid
