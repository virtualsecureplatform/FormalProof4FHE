import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCyclePath

/-! # The endpoint of a polynomial-length walk approximates the affine experiment -/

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

variable (D : ViewObserver k) (hk : 7 ≤ k) (t L : ℕ) (hl : 0 < L)
  (ht : 16 * (dimension k * dimension k) * L^2 ≤ t)

include hk hl ht in
theorem mix_function (s : Secret k) (G : Piv → ℝ) (hg : ∀ z, |G z| ≤ 2) :
    |heat T (fun z ↦ G (project k z)) t 0 - heat T (fun z ↦ G (project k z)) t (-(sig s))| ≤
      (nSq:ℝ) * (4 / (L:ℝ)) := by
  let F := heat T G t
  have he (z) : heat T (fun z ↦ G (project k z)) t z = F (project k z) :=
    heat_project T _ (direction_project k) G t z
  have hh (p x) : |F (x + T p) - F x| ≤ 1 / (L:ℝ) := by
    obtain ⟨b,hb⟩ := direction_zero k
    exact heat_gradient T b hb G hg p t L hl (by simpa using ht) x
  have hu (i : J) (x : Piv) :
      |F (x + project k (atom k i)) - F x| ≤ 4 / (L:ℝ) := by
    apply (atom_bound k F hk (by positivity : 0 ≤ 1 / (L:ℝ)) hh i x).trans
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨S,hS⟩ := sparse k s
  have hn : S.card ≤ nSq := (Finset.card_le_univ _).trans (by
    simp only [Triangle.Index,Fintype.card_fin,Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have ha := telescope (fun i ↦ project k (atom k i)) F S (project k (-(sig s)))
    (fun i _ ↦ hu i)
  rw [← map_sum,← hS,← map_add,neg_add_cancel] at ha
  rw [he,he]
  exact ha.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))

include hk hl ht in
theorem mix_point (s : Secret k) :
    |heat T (pointScore k D s) t 0 - heat T (pointScore k D s) t (-(sig s))| ≤
      (nSq:ℝ) * (4 / (L:ℝ)) := by
  let G := fun z ↦ centered k (adjusted k z) (readout k D) s
  apply mix_function k hk t L hl ht s G
  intro z
  have hr (x : Batch k) : |readout k D x| ≤ 1 := by
    rw [readout,Sketch.accept,abs_of_nonneg ENNReal.toReal_nonneg,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  unfold G centered
  apply (abs_sub _ _).trans
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (bounded _ _ fun _ ↦ bounded _ _ fun _ ↦ hr _) (bounded _ _ hr)

include hk hl ht in
theorem mix {ε : ℝ}
    (h : ∀ A, (∀ a ∈ A, Admissible k a) → ∀ z, |part k D 0 A z| ≤ ε) :
    |afterSteps k D t - Sketch.accept (U >>= D)| ≤
      (nSq:ℝ) * (4 / (L:ℝ)) + ((N+1:ℕ):ℝ)*ε := by
  let p := path T t
  let C := expectation p (fun z ↦ expectation ($ᵗ Secret k) fun s ↦ pointScore k D s (z - sig s))
  have hc : |C| ≤ ((N+1:ℕ):ℝ)*ε := bounded _ _ fun z ↦ peeled k D hk z h
  rw [after_eq,← map_zero (project k),← heat_project T _ (direction_project k),heat_law]
  simp only [zero_add]
  conv_lhs => arg 1; rw [← sub_zero (expectation _ _)]
  apply (abs_sub_le _ C 0).trans
  refine add_le_add ?_ (by simpa using hc)
  unfold C test Leakage.gap
  rw [Public.swap,Public.swap p,← SquaredBias.expectation_sub]
  apply bounded
  intro s
  have hm := mix_point k D hk t L hl ht s
  simp only [heat_law,zero_add,add_comm (-(sig s)),← sub_eq_add_neg] at hm
  exact hm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
