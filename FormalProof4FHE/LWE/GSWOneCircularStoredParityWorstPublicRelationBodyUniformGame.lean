import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationBodyUniform

/-! # The circular game as a restricted search on independent uniform matrices -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open ErrorBits (parity parity_val)
local notation "vec" => Fin pub → R

open PublicRelation.System (Algorithm complete FitsAll complete_gates)

variable (P : ∀ n, Partition n) (F : ∀ n, Strategy n)

theorem rate_iff_uniform :
    negligible (fun n ↦ ENNReal.ofReal (rate n (P n) (F n))) ↔
      negligible (fun n ↦ ENNReal.ofReal (uniformRate n (P n) (F n))) := by
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h slack_small)
    intro n
    apply ENNReal.ofReal_le_ofReal
    have hr : 0 ≤ rate n (P n) (F n) := by
      unfold rate rateAt expectation
      apply Finset.sum_nonneg
      intro _ _
      apply mul_nonneg ENNReal.toReal_nonneg
      apply Finset.sum_nonneg
      intro _ _
      apply mul_nonneg ENNReal.toReal_nonneg
      apply Finset.sum_nonneg
      intro _ _
      apply mul_nonneg ENNReal.toReal_nonneg
      apply Finset.sum_nonneg
      intro _ _
      exact mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> norm_num)
    have he := (abs_sub_le_iff.mp (compare_uniform n (P n) (F n))).2
    linarith only [hr,he,slack_pos n]
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add h h) slack_small)
  intro n
  apply ENNReal.ofReal_le_ofReal
  linarith only [(abs_sub_le_iff.mp (compare_uniform n (P n) (F n))).1]

theorem uniform_secure (hl : Hard dimension) (B : Polynomial ℕ)
    (hf : ∀ n t Z a, fits n (F n t Z a) (B.eval n)) :
    negligible (fun n ↦ ENNReal.ofReal (uniformRate n (P n) (F n))) :=
  (rate_iff_uniform P F).mp (secure hl P B F hf)

def UniformHard :=
  ∀ (B : Polynomial ℕ) (G : ∀ n, Algorithm n),
    (∀ n, FitsAll n (G n) (B.eval n)) →
    negligible (fun n ↦ ENNReal.ofReal (uniformRate n (P n) (replay n (P n) (G n))))

theorem circular_iff_uniform (hl : Hard dimension) :
    Circular ↔ UniformHard P := by
  rw [circular_iff_replay hl P]
  constructor
  · exact fun h B G hg ↦ (rate_iff_uniform P (fun n ↦ replay n (P n) (G n))).mp (h B G hg)
  exact fun h B G hg ↦ (rate_iff_uniform P (fun n ↦ replay n (P n) (G n))).mpr (h B G hg)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

/-- Only average success on a uniform matrix must be preserved. The
replacement may return a different short relation and use separate advice
for every secret, visible key and label. -/
def Simulation :=
  ∀ (B : Polynomial ℕ) (G : ∀ n, Algorithm n),
    (∀ n, FitsAll n (G n) (B.eval n)) →
    ∃ (L Q : Polynomial ℕ) (T : ∀ n, Strategy n) (δ : ℕ → ℝ),
      (∀ n t Z a, fits n (T n t Z a) (L.eval n)) ∧
      negligible (fun n ↦ ENNReal.ofReal (δ n)) ∧
      ∀ᶠ n in Filter.atTop, uniformRate n (P n) (replay n (P n) (G n)) ≤
        ((Q.eval n : ℕ) : ℝ) * uniformRate n (P n) (T n) + δ n

theorem circular_of_simulation (hl : Hard dimension) (ht : Simulation P) : Circular := by
  apply (circular_iff_uniform P hl).mpr
  intro B G hg
  obtain ⟨L,Q,T,δ,hf,hd,hr⟩ := ht B G hg
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (scaled Q (uniform_secure P T hl L hf)) hd)
  filter_upwards [hr] with n hn
  exact ENNReal.ofReal_le_ofReal hn

variable (p : Partition k)

noncomputable def exhaustive : Strategy k := fun t Z a C ↦
  witness k (errors k t (restore k t p Z a C))

theorem exhaustive_at : (1:ℝ)/2 ≤ rateAt k s p (exhaustive k p) := by
  have he (H : Seeds k) (A : Padding k) :
      (expectation (key s) fun X ↦
        if accepts k s p (exhaustive k p) H A X then (1:ℝ) else 0) =
      expectation (key s) fun X ↦ if unique k p (flags k X) H then (1:ℝ) else 0 := by
    apply expectation_congr_on_support
    intro X hx
    by_cases hu : unique k p (flags k X) H
    · have hh : accepts k s p (exhaustive k p) H A X := by
        refine ⟨hu,?_⟩
        unfold hit exhaustive
        rw [restore_eq k s p X H A hu]
        exact witness_valid k s X hx H A
      rw [ite_eq_left hh,ite_eq_left hu]
    rw [ite_eq_right (fun h ↦ hu h.1),ite_eq_right hu]
  simp only [rateAt,he,expectation_const]
  rw [swap ($ᵗ Seeds k) (key s)]
  conv_lhs => rw [← expectation_const (key s) ((1:ℝ)/2)]
  exact Span.mono_E _ fun X ↦ isolation k p (flags k X)

theorem exhaustive_uniform :
    (1:ℝ)/4 - slack k / 2 ≤ uniformRate k p (exhaustive k p) := by
  have hu : (1:ℝ)/2 ≤ rate k p (exhaustive k p) := by
    conv_lhs => rw [← expectation_const ($ᵗ Secret k) ((1:ℝ)/2)]
    exact Span.mono_E _ fun t ↦ exhaustive_at k t p
  linarith only [hu,(abs_sub_le_iff.mp (compare_uniform k p (exhaustive k p))).1]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.BodyBit.Isolated
