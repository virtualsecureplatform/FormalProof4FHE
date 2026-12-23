import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleRecovery
import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleDecline

/-! # One random step with exactly the same projected SIS challenge -/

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

noncomputable def sisAt (t : ℕ) :=
  expectation (path T t) (fun z ↦ jointSuccess k (shiftedGuess k f z))

theorem sis_law (t : ℕ) :
    sisAt k f t = expectation (path T t) (fun z ↦ expectation ($ᵗ HSeed k) fun H ↦
      expectation K fun v ↦
        if Solves k (matrix k H v) (candidate k v (f (update k z v))) then (1:ℝ) else 0) :=
  rfl

theorem sandwich (hk : 3 ≤ k) (t : ℕ) :
    recoveryAt k f t ≤ sisAt k f t ∧
    sisAt k f t ≤ recoveryAt k f t + (1/2:ℝ)^k := by
  have hb (z) : wins k (shiftedGuess k f z) ≤ jointSuccess k (shiftedGuess k f z) ∧
      jointSuccess k (shiftedGuess k f z) ≤ wins k (shiftedGuess k f z) + (1/2:ℝ)^k := by
    let g : ∀ j, Guess j := Function.update (fun _ _ _ ↦ false) k (shiftedGuess k f z)
    rw [exact_score]
    simpa only [g,Function.update_self] using Rows.comparison k hk g
  refine ⟨Span.mono_E _ (fun z ↦ (hb z).1),?_⟩
  unfold recoveryAt
  rw [← expectation_const (path T t) ((1/2:ℝ)^k),← expectation_add]
  exact Span.mono_E _ fun z ↦ (hb z).2

noncomputable def searchDrop (t : ℕ) :=
  (𝔼 i : Fin t, sisAt k f i.val) - (𝔼 i : Fin t, sisAt k f (i.val+1))

theorem search_eq (t : ℕ) :
    searchDrop k f t = (sisAt k f 0 - sisAt k f t) / (t:ℝ) := by
  rw [searchDrop,← Finset.expect_sub_distrib,Fintype.expect_eq_sum_div_card,
    Fin.sum_univ_eq_sum_range (fun i ↦ sisAt k f i - sisAt k f (i+1)),
    Fintype.card_fin,Finset.sum_range_sub']

theorem upper (hk : 3 ≤ k) (t : ℕ) :
    searchDrop k f t ≤ wins k f + (1/2:ℝ)^k := by
  have hu := (sandwich k f hk 0).2
  rw [recovery_zero] at hu
  have hn (i) := (recovery_nonneg k f i).trans (sandwich k f hk i).1
  rw [search_eq]
  by_cases ht : t = 0
  · subst t
    simpa using (hn 0).trans hu
  have hp : (1:ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
  rw [div_le_iff₀ (by positivity)]
  exact (sub_le_self _ (hn t)).trans
    (hu.trans (le_mul_of_one_le_right ((hn 0).trans hu) hp))

theorem lower (hk : 7 ≤ k) (t L : ℕ) (hl : 0 < L)
    (ht : 16 * nSq * L^2 ≤ t) {ε : ℝ}
    (h : ∀ w, expectation src (fun x ↦ Affine.response k f x w) ≤ ε) :
    wins k f ≤ (t:ℝ) * searchDrop k f t +
      ((nSq:ℝ) * (4 / (L:ℝ)) + (((N+1:ℕ):ℝ)*ε + (1/2:ℝ)^k)) := by
  have he : (t:ℝ) * searchDrop k f t = sisAt k f 0 - sisAt k f t := by
    by_cases hz : t = 0
    · simp [hz]
    rw [search_eq,mul_div_cancel₀ _ (by positivity)]
  rw [he]
  have hb := (sandwich k f (by omega) 0).1
  rw [recovery_zero] at hb
  linarith only [hb,(sandwich k f (by omega) t).2,recovery_mix k f hk t L hl ht h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
