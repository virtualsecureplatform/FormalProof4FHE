import FormalProof4FHE.LWE.GSWOneCircularStoredParityDual
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstKernel

/-! # When a simulated stored view yields an ordinary SIS solver -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical

variable (k : ℕ)
open Correction.Affine.Rigidity.Public.Rows (accepts nonzero)
open Correction.Affine.Rigidity.Public.Rows.Projection
open LatticeCrypto
abbrev Completion (j : ℕ) := Columns j → ProbComp (View j)

variable (f : Guess k) (P : Completion k)

def solveUniform (C : Columns k) : ProbComp (Solution k) :=
  (fun v ↦ candidate k v (f v)) <$> P C

noncomputable def rate (E : Columns k → View k → Prop) :=
  expectation ($ᵗ Columns k) fun C ↦ expectation (P C) fun v ↦
    if E C v then (1:ℝ) else 0

noncomputable def accepted :=
  rate k P fun _ v ↦ accepts k (raw k v) (f v)

noncomputable def lost :=
  rate k P fun C v ↦ accepts k (raw k v) (f v) ∧
    asMatrix k C *ᵥ candidate k v (f v) ≠ 0

set_option maxHeartbeats 800000 in
theorem accounting :
    accepted k f P = successOn k (solveUniform k f P) ($ᵗ Columns k) + lost k f P := by
  unfold accepted lost rate successOn
  rw [PartialSearch.event,← expectation_add]
  apply congrArg (expectation _)
  funext C
  unfold checkSolution solveUniform
  simp only [Functor.map_map]
  rw [← RandomCheck.indicator,expectation_map,← expectation_add]
  apply congrArg (expectation _)
  funext v
  have hn : candidate k v (f v) ≠ 0 := nonzero k _ _
  by_cases h : accepts k (raw k v) (f v) <;>
    by_cases he : asMatrix k C *ᵥ candidate k v (f v) = 0 <;>
    simp [Solves,hn,short_iff,h,he]

/-- Consistency is only needed on accepted proposals. -/
theorem consistent (h : ∀ C v, v ∈ support (P C) → accepts k (raw k v) (f v) →
    ∃ H, matrix k H v = C) : lost k f P = 0 := by
  unfold lost rate
  conv_rhs => rw [← expectation_const ($ᵗ Columns k) 0]
  apply congrArg (expectation _)
  funext C
  conv_rhs => rw [← expectation_const (P C) 0]
  apply expectation_congr_on_support
  intro v hv
  apply ite_eq_right
  rintro ⟨ha,he⟩
  obtain ⟨H,rfl⟩ := h C v hv ha
  exact he (Correction.Affine.Rigidity.Public.Rows.Projection.kernel k H v (f v))

theorem transfer_bound (hk : 8 * Dual.limit k < modulus k)
    (δ : ℝ) (hs : jointSuccess k f ≤ accepted k f P + δ) :
    jointSuccess k f ≤ 2 * LearningWithErrors.realAdvantage (Dual.problem k)
      (Dual.test k (solveUniform k f P)) + lost k f P + δ := by
  rw [accounting] at hs
  exact hs.trans (add_le_add (add_le_add (Dual.finite k _ hk) le_rfl) le_rfl)

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

abbrev SolverFamily := ∀ j, Columns j → ProbComp (Solution j)

/-- The caller supplies the class of admissible matrix-only solvers.
A completion may depend on the recovery family. -/
def Preserves (allowed : SolverFamily → Prop) : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
    ∃ (Q : Polynomial ℕ) (P : ∀ j, Completion j) (δ : ℕ → ℝ),
      allowed (fun j ↦ solveUniform j (F j) (P j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (lost j (F j) (P j))) ∧
      ∀ᶠ j in Filter.atTop, jointSuccess j (F j) ≤
        ((Q.eval j : ℕ) : ℝ) * accepted j (F j) (P j) + δ j

theorem uniform_of_failure (hl : Hard dimension) {allowed : SolverFamily → Prop}
    (hp : Preserves allowed) (hc : ¬Circular) :
    ∃ S : SolverFamily, allowed S ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (successOn j (S j) ($ᵗ Columns j))) := by
  by_contra! hn
  apply hc
  rw [circular_iff_joint hl]
  intro B F hf
  obtain ⟨Q,P,δ,hs,hd,he,hb⟩ := hp B F hf
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (scaled Q (negligible_ofReal_add (hn _ hs) he)) hd)
  filter_upwards [hb] with j hj
  apply ENNReal.ofReal_le_ofReal
  rwa [accounting] at hj

theorem dual_of_failure (hl : Hard dimension) {allowed : SolverFamily → Prop}
    (hp : Preserves allowed) (hc : ¬Circular) :
    ∃ S : SolverFamily, allowed S ∧ ¬negligible (fun j ↦ ENNReal.ofReal
      (LearningWithErrors.realAdvantage (Dual.problem j) (Dual.test j (S j)))) := by
  obtain ⟨S,hs,hn⟩ := uniform_of_failure hl hp hc
  exact ⟨S,hs,fun h ↦ hn (Dual.secure S h)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
