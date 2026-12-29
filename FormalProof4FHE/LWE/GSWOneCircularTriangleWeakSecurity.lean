import FormalProof4FHE.LWE.GSWOneCircularTriangleWeakPrices

/-! # Weak security of the short table suffices for all polynomial stored observers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleWeak
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)
open TriangleCenter (yes)
open VoteCurve (ballot toss boosts)
open scoped Topology

/-! ## Amplification of the shuffled compiler on the original triangular distribution -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "test" => IntervalTriangle.Table k → ProbComp Bool
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)

/-- The auxiliary input is a single table, shared by all votes. -/
def reader (r : ℕ) (F : offer) : test := fun X ↦
  ballot (toss (honest >>= F) (fair >>= F)) (levels k r) (TriangleShuffle.reader k F X)

noncomputable def budget (r : ℕ) (P : Polynomial ℕ) :=
  cap r * (TriangleShuffle.budget P + 1)

theorem efficient (r : ℕ) (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) :
    Mixture (IntervalTriangle.signals k) (reader k r F) ((budget r P).eval k) := by
  have h := VoteCurve.cost (TriangleShuffle.efficient k P F hf)
    (toss (honest >>= F) (fair >>= F)) (levels k r)
  apply TableMoment.grow h
  simp only [budget, Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one]
  exact Nat.mul_le_mul_right _ (upper k r)

noncomputable def gap (F : offer) := |score honest F - score fair F|

noncomputable def outcome (r : ℕ) (F : offer) :=
  IntervalTriangle.difference k (reader k r F)

theorem transfer (he : B ≤ v) (r : ℕ) (F : offer) :
    |outcome k r F - boosts (levels k r) (gap k F / 2)| ≤ drift k r :=
  VoteCurve.compare (IntervalTriangle.source k) ($ᵗ IntervalTriangle.Table k)
    (TriangleShuffle.reader k F) (honest >>= F) (fair >>= F) (levels k r)
    (TriangleShuffle.source k he F) (TriangleShuffle.reference k F)

theorem finite (he : B ≤ v) (r : ℕ) (F : offer) :
    gap k F / 2 ≤ (1/2:ℝ)^(bits k r) ∨ 1 - outcome k r F ≤ error k r := by
  have hh := VoteCurve.unit (honest >>= F)
  have hu := VoteCurve.unit (fair >>= F)
  have h₀ : 0 ≤ gap k F / 2 := div_nonneg (abs_nonneg _) (by norm_num)
  have h₁ : gap k F / 2 ≤ 1 := by
    change |yes (honest >>= F) - yes (fair >>= F)| / 2 ≤ 1
    rw [div_le_iff₀ (by norm_num),abs_le]
    constructor <;> linarith [hh.1,hh.2,hu.1,hu.2]
  rcases VoteCurve.amplify h₀ h₁ (bits k r) with hm|hm
  · exact Or.inl hm
  right
  change 1 - boosts (levels k r) (gap k F / 2) ≤ tail k r at hm
  rw [error]
  linarith [(abs_le.mp (transfer k he r F)).1]

theorem reverse (he : B ≤ v) (r : ℕ) (F : offer) :
    outcome k r F ≤ 2^(levels k r) * gap k F + drift k r := by
  have ht := (abs_le.mp (transfer k he r F)).2
  have hh := VoteCurve.unit (honest >>= F)
  have hu := VoteCurve.unit (fair >>= F)
  have hm : (yes (honest >>= F) + yes (fair >>= F))/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hh.1,hu.1],by linarith [hh.2,hu.2]⟩
  have hx := VoteCurve.lip hm hh hu (levels k r)
  rw [VoteCurve.separation hh hu] at hx
  change boosts (levels k r) (gap k F / 2) ≤ 2^(levels k r) * gap k F at hx
  linarith

theorem original (F : offer) :
    |adv F - gap k F| ≤ IntervalTriangle.baseline k F := by
  unfold GSWOneCircular.advantage ProbComp.boolDistAdvantage gap IntervalTriangle.baseline score
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

end

/-! ## A weak single-table condition for all polynomial stored readers -/

section

def Near (F : Observers) := negligible (fun i ↦ ENNReal.ofReal (gap i (F i)))
def Compiled (F : Observers) := ∀ r : ℕ, Weak (fun i ↦ outcome i r (F i))

theorem criterion (g : ℕ → ℝ) (output : ℕ → ℕ → ℝ) (hn : ∀ i, 0 ≤ g i)
    (hu : ∀ r, ∀ᶠ i in atTop, output i r ≤ 2^(levels i r) * g i + drift i r)
    (hl : ∀ r, ∀ᶠ i in atTop,
      g i / 2 ≤ (1/2:ℝ)^(bits i r) ∨ 1 - output i r ≤ error i r) :
    negligible (fun i ↦ ENNReal.ofReal (g i)) ↔ ∀ r, Weak (fun i ↦ output i r) := by
  constructor
  · intro h r
    apply of_small
    have hh (i : ℕ) : 2^(levels i r) ≤ (cap r).eval i :=
      (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _).trans (upper i r)
    have ht : negligible (fun i ↦ ENNReal.ofReal (2^(levels i r) * g i)) := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using! multiply (cap r) hh h
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht (drift_small r))
    filter_upwards [hu r] with i hi
    exact ENNReal.ofReal_le_ofReal hi
  · intro h
    refine cutoff hn fun r ↦ ?_
    filter_upwards [hl r,avoids (h r) (error_small r)] with i hi hh
    exact hi.resolve_right (not_le.mpr hh)

theorem amplified (F : Observers) : Near F ↔ Compiled F := by
  refine criterion (fun i ↦ gap i (F i)) (fun i r ↦ outcome i r (F i)) (fun _ ↦ abs_nonneg _) ?_ ?_
  · intro r
    filter_upwards [IntervalTriangle.enough] with i hi
    exact reverse i hi r (F i)
  · intro r
    filter_upwards [IntervalTriangle.enough] with i hi
    exact finite i hi r (F i)

/-- The extra guarantee here concerns arbitrary polynomial readers on
one genuine triangular table versus a uniform table. -/
def Private := ∀ (P : Polynomial ℕ) (D : Readers), Efficient P D →
  Weak (fun k ↦ IntervalTriangle.difference k (D k))

theorem of_private (h : Private) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    Near F := by
  rw [amplified]
  intro r
  exact h (budget r P) (fun i ↦ reader i r (F i)) (fun i ↦ efficient i r P _ (hf i))
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem compiled (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Compiled F :=
  (ActiveSet.negligible_iff (IntervalTriangle.zero_private hl P F hf)
    (Eventually.of_forall fun i ↦ original i (F i))).trans (amplified F)

theorem full_iff (hl : regular) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled F :=
  ⟨fun h P F hf ↦ (compiled hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled hl P F hf).mpr (h P F hf)⟩

theorem family (hl : regular) (h : Private) : Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff hl).mpr ?_⟩
  exact fun P F hf ↦ (amplified F).mp (of_private h P F hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.TriangleWeak
