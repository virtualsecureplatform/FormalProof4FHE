import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleSearch

/-! # Characterization by one-sided loss on the same SIS instance -/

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

variable (f : Guess k)
local notation "src" => Correction.source k

noncomputable def solveAt (z : Piv) :=
  expectation ($ᵗ HSeed k) fun H ↦ expectation K fun v ↦
    if Solves k (matrix k H v) (candidate k v (f (update k z v))) then (1:ℝ) else 0

theorem consecutive (t : ℕ) :
    sisAt k f (t+1) = expectation (path T t) (fun z ↦
      expectation ($ᵗ (I × I)) (fun b ↦ solveAt k f (z + T b))) := by
  rw [sis_law,path]
  simp only [Span.bind_E,expectation_pure]
  rw [Public.swap]
  unfold solveAt
  simp only [add_comm (T _)]

theorem paired (t : ℕ) :
    searchDrop k f t = 𝔼 i : Fin t, expectation (path T i.val) fun z ↦
      solveAt k f z - expectation ($ᵗ (I × I)) (fun b ↦ solveAt k f (z + T b)) := by
  rw [searchDrop,← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro i _
  rw [consecutive,SquaredBias.expectation_sub]
  rfl

open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-- Only a decrease in success contributes. The same candidate circuit runs at both times. -/
def Preserves (F : ∀ j, Guess j) : Prop :=
  ∀ P : Polynomial ℕ, negligible (fun j ↦ ENNReal.ofReal
    (searchDrop j (F j) ((horizon P).eval j)))

theorem recovery_iff_preserves (hl : Hard dimension) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) ↔ Preserves F := by
  constructor
  · intro hw P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hw
      DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [Filter.eventually_ge_atTop 3] with j hj
    exact ENNReal.ofReal_le_ofReal (upper j (F j) hj _)
  intro hs
  obtain ⟨ε,he,hu⟩ := uniform_affine F hl hf
  refine precision (f := fun j ↦ searchDrop j (F j)) hs
    (negligible_ofReal_add (scaled (size+1) he) DiscreteGaussianTail.half_pow_negligible) ?_
  intro j hj t L hL ht
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq]
  exact lower j _ hj t L hL ht (hu j)

theorem circular_iff_search_drop (hl : Hard dimension) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j)) → Preserves F := by
  rw [circular_iff_oneWay hl]
  exact ⟨fun hw B F hf ↦ (recovery_iff_preserves hl B F hf).mp (hw B F hf),
    fun hs B F hf ↦ (recovery_iff_preserves hl B F hf).mpr (hs B F hf)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
