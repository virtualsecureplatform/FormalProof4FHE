import FormalProof4FHE.LWE.GSWOneCircularSumVotesDominate

/-! # An equivalent criterion for a polynomially dominated input law -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SumVotes
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)
open TriangleWeak (Weak)

/-! ## Transporting an inverse-polynomial testing error through polynomial losses -/

section

theorem recover {f g' δ : ℕ → ℝ} {a : ℕ} (hf : Weak f)
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hc : ∀ᶠ i in atTop, 1 - f i ≤ (i:ℝ)^a * (1-g' i+δ i)) : Weak g' := by
  refine SampleTest.transport (f := fun i ↦ g' i-δ i) ?_ hd
    (Eventually.of_forall fun i ↦ by linarith)
  obtain ⟨z,hz⟩ := hf
  refine ⟨z+a,?_⟩
  filter_upwards [hz,hc] with i hi hu
  rw [pow_add,mul_assoc,show 1-(g' i-δ i) = 1-g' i+δ i by ring]
  exact hi.trans (mul_le_mul_of_nonneg_left hu (by positivity))

theorem forward {f g' δ : ℕ → ℝ} {a : ℕ}
    (hg : negligible (fun i ↦ ENNReal.ofReal (g' i)))
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hc : ∀ᶠ i : ℕ in atTop, 1 ≤ (i:ℝ)^a * (1-f i+g' i+δ i)) : Weak f := by
  refine SampleTest.transport (f := fun i ↦ f i - (g' i+δ i)) ?_
    (negligible_ofReal_add hg hd) (Eventually.of_forall fun i ↦ by linarith)
  refine ⟨a,?_⟩
  filter_upwards [hc] with i hi
  rwa [show 1-(f i-(g' i+δ i)) = 1-f i+g' i+δ i by ring]

theorem small_outcome {F : Observers} (h : TriangleWeak.Near F) (r : ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (TriangleWeak.outcome i r (F i))) := by
  have hm (i : ℕ) : 2^(TriangleWeak.levels i r) ≤ (TriangleWeak.cap r).eval i :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _).trans (TriangleWeak.upper i r)
  have ht : negligible (fun i ↦ ENNReal.ofReal
      (2^(TriangleWeak.levels i r) * TriangleWeak.gap i (F i))) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using!
      TriangleWeak.multiply (TriangleWeak.cap r) hm h
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht (TriangleWeak.drift_small r))
  filter_upwards [IntervalTriangle.enough] with i hi
  exact ENNReal.ofReal_le_ofReal (TriangleWeak.reverse i hi r (F i))

end

/-! ## Equivalence to testing a single law with a polynomial bound on selection -/

section

abbrev Laws := ∀ i, ProbComp (Table i)

def Covered (μ : Laws) := ∃ a : ℕ, ∀ᶠ i : ℕ in atTop, Dominated i (μ i) ((i:ℝ)^a)

def Compiled (μ : Laws) (F : Observers) :=
  ∀ r : ℕ, Weak (fun i ↦ gap i (μ i) (votes i r (F i)))

def Private (μ : Laws) := ∀ (P : Polynomial ℕ) (F : Readers), Efficient P F →
  Weak (fun i ↦ gap i (μ i) (F i))
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem compiled (hl : regular) {μ : Laws} (hm : Covered μ)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure IntervalCover.noise F ↔ Compiled μ F := by
  obtain ⟨a,ha⟩ := hm
  rw [TriangleWeak.compiled hl P F hf]
  have hn (i : ℕ) (hi : 1 ≤ i) : 1 ≤ (i:ℝ)^a := one_le_pow₀ (by exact_mod_cast hi)
  constructor
  · intro h r
    obtain ⟨δ,hd,hc⟩ := uniform hl r P F hf
    refine forward (a := a) (small_outcome ((TriangleWeak.amplified F).mpr h) r)
      (δ := fun i ↦ 2*δ i) ?_ ?_
    · simpa only [two_mul] using negligible_ofReal_add hd hd
    filter_upwards [ha,hc,eventually_ge_atTop 1] with i hi hu hx
    exact (finite i (hn i hx) hi hu).2
  intro h r
  obtain ⟨δ,hd,hc⟩ := uniform hl r P F hf
  refine recover (a := a) (h r) (δ := fun i ↦ 2*δ i) ?_ ?_
  · simpa only [two_mul] using negligible_ofReal_add hd hd
  filter_upwards [ha,hc,eventually_ge_atTop 1] with i hi hu hx
  exact (finite i (hn i hx) hi hu).1

theorem full_iff (hl : regular) {μ : Laws} (hm : Covered μ) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled μ F :=
  ⟨fun h P F hf ↦ (compiled hl hm P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl hm P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) {μ : Laws} (hm : Covered μ) (ha : Private μ) :
    Operational.Reusable IntervalCover.noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff hl hm).mpr fun P F hf r ↦ ?_⟩
  exact ha (budget r P) (fun i ↦ votes i r (F i)) (fun i ↦ (efficient i r P _ (hf i)).1)

end

end FormalProof4FHE.LWE.GSWOneCircular.SumVotes
