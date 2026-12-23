import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleAverage

/-! # Isolating the exact loss before the fixed horizon for each observer -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (O : ∀ j, ViewObserver j) (m : ℕ → ℕ)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)
    (hm : ∀ j, threshold j ≤ m j)

theorem abs_mean {X : Type} [Fintype X] (p : ProbComp X) (f : X → ℝ) :
    |expectation p f| ≤ expectation p (fun x ↦ |f x|) := by
  unfold expectation
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]

theorem endpoint_bound (t : ℕ) :
    |afterSteps k D t - Sketch.accept (U >>= D)| ≤ averageGap k D t := by
  rw [after_eq,heat_law]
  simp only [zero_add]
  exact abs_mean _ _

include hl ho hm in
theorem endpoint_secure :
    negligible (fun j ↦ ENNReal.ofReal |afterSteps j (O j) (m j) -
      Sketch.accept (ideal (native j) (dimension j) (publicSamples j) >>= O j)|) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (endpoint_bound j _ _))
    (average_secure O m hl B ho hm)

theorem observer_error (t : ℕ) :
    abs (|Leakage.gap k Q (readout k D)| - (t:ℝ) * |decline k D t|) ≤ averageGap k D t := by
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t),← abs_mul,total_decline,key_law]
  apply (abs_abs_sub_abs_le _ _).trans
  rw [sub_sub_sub_cancel_left]
  exact endpoint_bound k D t

theorem solver_error (f : Guess k) (hk : 3 ≤ k) (t : ℕ) :
    |wins k f - (t:ℝ) * searchDrop k f t| ≤ sisAt k f t + (1/2:ℝ)^k := by
  have he : (t:ℝ) * searchDrop k f t = sisAt k f 0 - sisAt k f t := by
    by_cases hz : t = 0
    · simp [hz]
    rw [search_eq,mul_div_cancel₀ _ (by positivity)]
  have h := sandwich k f hk 0
  rw [recovery_zero] at h
  have hn := (recovery_nonneg k f t).trans (sandwich k f hk t).1
  rw [he,abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ (1/2)^k by positivity]

include hl ho in
theorem observer_iff :
    negligible (fun j ↦ ENNReal.ofReal |Leakage.gap j
      (StoredParity.signal (native j) (publicSamples j)) (readout j (O j))|) ↔
    negligible (fun j ↦ ENNReal.ofReal |decline j (O j) (duration.eval j)|) := by
  have ha := average_secure O _ hl B ho enough
  constructor
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg ha)
    intro j
    apply ENNReal.ofReal_le_ofReal
    have hp : (1:ℝ) ≤ (duration.eval j : ℕ) := by rw [duration_eval]; simp
    apply (le_mul_of_one_le_left (abs_nonneg _) hp).trans
    linarith only [(abs_le.mp (observer_error j (O j) (duration.eval j))).1]
  intro hd
  refine negligible_of_le ?_ (negligible_ofReal_add (scaled duration hd) ha)
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add'.mp (abs_le.mp (observer_error j (O j) _)).2

include hl in
theorem circular_iff_endpoint :
    Circular ↔ ∀ (P : Polynomial ℕ) (A : ∀ j, ViewObserver j), Small A P →
      negligible (fun j ↦ ENNReal.ofReal |decline j (A j) (duration.eval j)|) := by
  rw [circular_iff_oneWay hl,← pseudorandom_iff_oneWay,pseudo_iff]
  exact ⟨fun h P A ha ↦ (observer_iff A hl P ha).mp (h P A ha),
    fun h P A ha ↦ (observer_iff A hl P ha).mpr (h P A ha)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
