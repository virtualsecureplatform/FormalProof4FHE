import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleDifference

/-! # Off-diagonal tests of an array of independent paths -/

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

local notation "μ" => path (direction k) (duration.eval k)
local notation "Δ" => Edges k
variable (hl : Hard dimension) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

variable (m : ℕ)
local notation "A" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

theorem two_paths (i j : Fin m) (hij : i ≠ j) (G : Δ → Δ → ℝ) :
    (expectation ν fun z ↦ G (z i) (z j)) =
      expectation μ fun u ↦ expectation μ fun v ↦ G u v := by
  let g : Δ × Δ → ℝ := fun p ↦ G p.1 p.2
  have he := FiniteProduct.evalDist_bind_fin_mOfFn_two_coordinates m
    (fun _ ↦ μ) i j hij (by simp) (fun u v ↦ pure (u,v))
  simpa only [ProbComp.sampleIID,Span.bind_E,expectation_pure,g] using
    expectation_congr_evalDist he g

def Isolated (x : View k) (z : A) : Prop :=
  ∀ i j, Good k f x (z j - z i) ↔ i = j

noncomputable def isolatedMass :=
  expectation K fun x ↦ expectation ν fun z ↦ if Isolated k f m x z then (1:ℝ) else 0

noncomputable def entryCost (x : View k) (z : A) (ij : Fin m × Fin m) :=
  if ij.1 = ij.2 then 0 else credit k f x (z ij.2 - z ij.1)

theorem nonnegative (x : View k) (z : A) (ij : Fin m × Fin m) :
    0 ≤ entryCost k f m x z ij := by
  unfold entryCost credit
  split_ifs <;> norm_num

theorem isolated_point (hm : 0 < m) (x : View k) (z : A) :
    (if Isolated k f m x z then (1:ℝ) else 0) ≤ credit k f x 0 ∧
    credit k f x 0 ≤ (if Isolated k f m x z then (1:ℝ) else 0) +
      ∑ ij, entryCost k f m x z ij := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun ij _ ↦ nonnegative k f m x z ij)
  by_cases he : Isolated k f m x z
  · have hg := (he ⟨0,hm⟩ ⟨0,hm⟩).mpr rfl
    rw [sub_self] at hg
    simp [credit,he,hg,hn]
  rw [ite_eq_right he]
  by_cases hg : Good k f x 0
  · have hx : ∃ i j, i ≠ j ∧ Good k f x (z j - z i) := by
      by_contra! hc
      apply he
      intro i j
      by_cases hij : i = j
      · subst j; simp [hg]
      simp [hij,hc i j hij]
    obtain ⟨i,j,hij,h⟩ := hx
    have hl := Finset.single_le_sum (s := Finset.univ)
      (fun ij _ ↦ nonnegative k f m x z ij) (Finset.mem_univ (i,j))
    simp [entryCost,hij,credit,h] at hl
    simpa [credit,hg,entryCost] using hl
  simp [credit,hg,hn]

theorem paired_nonneg : 0 ≤ pairedCredit k f := by
  unfold pairedCredit expectation
  iterate 3
    refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  simp only [credit]
  split <;> norm_num

theorem entry_expectation (ij : Fin m × Fin m) :
    (expectation K fun x ↦ expectation ν fun z ↦ entryCost k f m x z ij) ≤
      pairedCredit k f := by
  rw [Public.swap]
  by_cases h : ij.1 = ij.2
  · simp only [entryCost,h,ite_true,expectation_const]
    exact paired_nonneg _ _
  simp only [entryCost,ite_eq_right h]
  exact (two_paths k m _ _ h (fun u v ↦ expectation K fun x ↦ credit k f x (v-u))).le

theorem sum_expect {X Y : Type} [Fintype X] [Fintype Y] (p : ProbComp X) (g : X → Y → ℝ) :
    expectation p (fun x ↦ ∑ y, g x y) = ∑ y, expectation p (fun x ↦ g x y) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem total_cost :
    (expectation K fun x ↦ expectation ν fun z ↦ ∑ ij, entryCost k f m x z ij) ≤
      ((m*m:ℕ):ℝ) * pairedCredit k f := by
  simp_rw [sum_expect]
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
    using Finset.sum_le_sum (s := Finset.univ) (fun ij _ ↦ entry_expectation k f m ij)

theorem isolated_bounds (hm : 0 < m) :
    isolatedMass k f m ≤ sisAt k f 0 ∧
    sisAt k f 0 ≤ isolatedMass k f m + ((m*m:ℕ):ℝ)*pairedCredit k f := by
  rw [← at_origin,isolatedMass]
  constructor
  · apply Span.mono_E
    intro x
    rw [← expectation_const ν (credit k f x 0)]
    exact Span.mono_E _ fun z ↦ (isolated_point k f m hm x z).1
  apply le_trans _ (add_le_add le_rfl (total_cost k f m))
  rw [← expectation_add]
  apply Span.mono_E
  intro x
  rw [← expectation_add,← expectation_const ν (credit k f x 0)]
  exact Span.mono_E _ fun z ↦ (isolated_point k f m hm x z).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
