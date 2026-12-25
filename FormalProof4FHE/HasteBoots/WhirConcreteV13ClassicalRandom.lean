module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalIdeal
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalResources

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalRandom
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
open WhirConcreteV13ClassicalCost (work total checks attempts)
open WhirConcreteV13ClassicalIdeal (play ever)
open WhirConcreteV13ClassicalResources (time)
open WhirConcreteV13Key (Coins)
open WhirDynamicSecurity (experiment)
open WhirHonestStreamPrice (cap)

/-- A single draw may jointly select the entire private random tape,
advice, initial state, nonuniform code, key coins and mask streams.
Independent server salts and the ideal oracle are sampled separately. -/
structure Family (n : ℕ) (Ω S : Type) where
  key : Ω → Coins
  pads : Ω → Fin n → Pads
  code : Ω → Machine n S
  initial : Ω → S

variable {n : ℕ} {S Ω : Type} (fit : n ≤ 2^64)
    (F : Family n Ω S)

def output (x : Ω × Raw n) (j : ℕ) :=
  play fit (F.pads x.1) (F.code x.1) (F.key x.1) j (F.initial x.1) x.2

def failure (W : ℕ) := {x : Ω × Raw n | ∃ j,
  (output fit F x j).bad ∧ work (output fit F x j).trace ≤ W}

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

def ideal (n : ℕ) := μ.prod (experiment n)

theorem mix (E : Ω → Set (Raw n)) (b : ENNReal) (le : ∀ r, experiment n (E r) ≤ b) :
    ideal μ n {x | x.2 ∈ E x.1} ≤ b := by
  let B := {x : Ω × Raw n | x.2 ∈ toMeasurable (experiment n) (E x.1)}
  have m : MeasurableSet B :=
    WhirMultiObserve.branch (f := fun x : Ω × Raw n => x.1)
      (fun r => measurable_fst (measurableSet_singleton r))
      (fun r x => x.2 ∈ toMeasurable (experiment n) (E r))
      (fun _ => measurable_snd (measurableSet_toMeasurable _ _))
  have p : IsProbabilityMeasure (experiment n) := by
    unfold experiment WhirDynamicFiber.iid
    infer_instance
  refine (measure_mono (t := B) (fun x h => subset_toMeasurable _ _ h)).trans ?_
  exact WhirDynamicFiber.sections μ (experiment n) B m b fun r =>
    (measure_toMeasurable (μ := experiment n) (E r)).le.trans (le r)

theorem security (W : ℕ) :
    ideal μ n (failure fit F W) ≤ (W : ENNReal) / 2^128 :=
  mix μ (fun r => ever fit (F.pads r) (F.code r) (F.key r) (F.initial r) W) _
    (fun r => WhirConcreteV13ClassicalIdeal.anytime fit (F.pads r) (F.code r) (F.key r) (F.initial r) W)

theorem lifetime :
    ideal μ n (failure fit F (2^48)) ≤ 1 / 2^80 := by
  refine (security fit F μ _).trans (le_of_eq ?_)
  rw [Nat.cast_pow,Nat.cast_ofNat,ENNReal.div_eq_div_iff
    (by positivity) (by finiteness) (by positivity) (by finiteness),mul_one,← pow_add]

theorem timed (T : ℕ) :
    ideal μ n {x | ∃ j, (output fit F x j).bad ∧ time (output fit F x j).trace ≤ T}
      ≤ (T : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans (security fit F μ T)
  rintro x ⟨j,bad,h⟩
  exact ⟨j,bad,(WhirConcreteV13ClassicalResources.overhead _).trans h⟩

theorem clock (T : ℕ) :
    ideal μ n {x | (output fit F x T).bad} ≤ (((2+cap)*T : ℕ) : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans (security fit F μ ((2+cap)*T))
  intro x bad
  exact ⟨T,bad,(WhirConcreteV13ClassicalResources.clock
    (WhirConcreteV13ClassicalVisible.key (F.key x.1) x.2.2) (F.pads x.1)
    (session fit x.2) (fun _ => none) x.2.2 (F.code x.1) T (F.initial x.1)).2⟩

theorem limited (T A : ℕ)
    (le : ∀ x, total attempts (output fit F x T).trace ≤ A) :
    ideal μ n {x | (output fit F x T).bad} ≤ ((2*T + cap*A : ℕ) : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans (security fit F μ (2*T + cap*A))
  intro x bad
  refine ⟨T,bad,?_⟩
  exact (WhirConcreteV13ClassicalResources.clock
    (WhirConcreteV13ClassicalVisible.key (F.key x.1) x.2.2) (F.pads x.1)
    (session fit x.2) (fun _ => none) x.2.2 (F.code x.1) T (F.initial x.1)).1.trans
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (le x)))

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalRandom
