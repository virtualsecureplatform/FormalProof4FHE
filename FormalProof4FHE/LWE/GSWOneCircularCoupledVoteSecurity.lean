import FormalProof4FHE.LWE.GSWOneCircularCoupledVoteChoice

/-! # Equivalence between full security and the weak test for compiled votes -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CoupledVote
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open VoteCurve (ballot toss boosts)
open TriangleWeak (Weak Private levels bits cap)

/-! ## Both orders of the weak criterion for centered votes -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "test" => IntervalTriangle.Table k → ProbComp Bool
local notation "Tr" => IntervalTriangle.Table k
local notation "cost" => IntervalTriangle.cost k

open TriangleWeak (drift error tail)

/-- One short input and fresh coins at every leaf, including both
stored reference experiments used for centering. -/
def reader (r : ℕ) (F : offer) : test := fun X ↦
  ballot (toss (actual k F) (reference k F)) (levels k r) (paired k F X)

noncomputable def budget (r : ℕ) (P : Polynomial ℕ) := cap r * (size P + 1)

theorem efficient (r : ℕ) (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) :
    Mixture (IntervalTriangle.signals k) (reader k r F) ((budget r P).eval k) := by
  apply TableMoment.grow (VoteCurve.cost (paired_size k P F hf)
    (toss (actual k F) (reference k F)) (levels k r))
  simp only [budget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one]
  exact Nat.mul_le_mul_right _ (TriangleWeak.upper k r)

noncomputable def outcome (r : ℕ) (F : offer) :=
  IntervalTriangle.difference k (reader k r F)

theorem transfer (he : B ≤ v) (r : ℕ) (F : offer) :
    |outcome k r F - boosts (levels k r) (gap k F / 2)| ≤ drift k r :=
  VoteCurve.compare (IntervalTriangle.source k) ($ᵗ Tr)
    (paired k F) (actual k F) (reference k F) (levels k r) (source k he F) (ideal k F)

theorem finite (he : B ≤ v) (r : ℕ) (F : offer) :
    gap k F / 2 ≤ (1/2:ℝ)^(bits k r) ∨ 1 - outcome k r F ≤ error k r := by
  have h₀ : 0 ≤ gap k F / 2 := div_nonneg (abs_nonneg _) (by norm_num)
  have h₁ : gap k F / 2 ≤ 1 := by
    have hh := VoteCurve.unit (actual k F)
    have hu := VoteCurve.unit (reference k F)
    rw [gap,div_le_iff₀ (by norm_num),abs_le]
    constructor <;> linarith [hh.1,hh.2,hu.1,hu.2]
  rcases VoteCurve.amplify h₀ h₁ (bits k r) with hm|hm
  · exact Or.inl hm
  right
  change 1 - boosts (levels k r) (gap k F / 2) ≤ tail k r at hm
  rw [error]
  linarith [(abs_le.mp (transfer k he r F)).1]

theorem reverse (he : B ≤ v) (r : ℕ) (F : offer) :
    outcome k r F ≤ 2^(levels k r) * gap k F + drift k r := by
  have hh := VoteCurve.unit (actual k F)
  have hu := VoteCurve.unit (reference k F)
  have hm : (yes (actual k F) + yes (reference k F))/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hh.1,hu.1],by linarith [hh.2,hu.2]⟩
  have hx := VoteCurve.lip hm hh hu (levels k r)
  rw [VoteCurve.separation hh hu] at hx
  change boosts (levels k r) (gap k F / 2) ≤ 2^(levels k r) * gap k F at hx
  linarith [(abs_le.mp (transfer k he r F)).2]

end

/-! ## Exact weak criterion without a separate baseline hypothesis -/

section

def Compiled (F : Observers) := ∀ r : ℕ, Weak (fun i ↦ outcome i r (F i))

theorem half (F : Observers) :
    DigitSlice.Secure noise F ↔ negligible (fun i ↦ ENNReal.ofReal (gap i (F i))) := by
  constructor
  · intro h
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) h
    rw [← identity i (F i)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · intro h
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add h h)
    exact (identity i (F i)).ge

/-- No computational hypothesis is used for this equivalence. -/
theorem compiled (F : Observers) : DigitSlice.Secure noise F ↔ Compiled F := by
  rw [half]
  refine TriangleWeak.criterion (fun i ↦ gap i (F i)) (fun i r ↦ outcome i r (F i))
    (fun _ ↦ abs_nonneg _) ?_ ?_
  · intro r
    filter_upwards [IntervalTriangle.enough] with i hi
    exact reverse i hi r (F i)
  · intro r
    filter_upwards [IntervalTriangle.enough] with i hi
    exact finite i hi r (F i)

theorem full_iff :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled F :=
  ⟨fun h P F hf ↦ (compiled F).mp (h P F hf),
    fun h P F hf ↦ (compiled F).mpr (h P F hf)⟩

theorem secure (h : Private) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F := by
  rw [compiled]
  intro r
  exact h (budget r P) (fun i ↦ reader i r (F i)) (fun i ↦ efficient i r P _ (hf i))

/-- The weak testing premise refers to the genuine quadratic short table. -/
theorem family (h : Private) : Operational.Reusable noise ∧ Full :=
  ⟨Operational.interval_correct,secure h⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.CoupledVote
