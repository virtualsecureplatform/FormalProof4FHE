import FormalProof4FHE.LWE.GSWOneCircularHintListsLaw

/-! # Weak list membership for the original stored key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintLists
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleWeak (Weak)

/-! ## All polynomial list lengths -/

section

abbrev Queries (l : ℕ → ℕ) :=
  ∀ i, ProbComp (Bits ((aux i).choose 2) × (Fin (l i) → Bits ((aux i).choose 2)))

abbrev Tests (l : ℕ → ℕ) :=
  ∀ i, (Fin (l i) → Bits ((aux i).choose 2)) → Table i → ProbComp Bool

def EfficientAt {l : ℕ → ℕ} (P : Polynomial ℕ) (D : Tests l) :=
  ∀ i A, Mixture (IntervalTriangle.signals i) (D i A) (P.eval i)

def Fallible {l : ℕ → ℕ} (μ : Queries l) (D : Tests l) :=
  Weak (fun i ↦ success i (μ i) (D i))

def Private {l : ℕ → ℕ} (μ : Queries l) :=
  ∀ (P : Polynomial ℕ) (D : Tests l), EfficientAt P D → Fallible μ D

def Compiled {l : ℕ → ℕ} (μ : Queries l) (F : Observers) :=
  ∀ r : ℕ, Fallible μ (fun i ↦ answer i r (F i))

variable {l : ℕ → ℕ} (μ : Queries l)

theorem forward (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (h : TriangleWeak.Compiled F) : Compiled μ F := by
  intro r
  obtain ⟨δ,_,hd⟩ := HintPattern.uniform hl P F hf r
  refine SumVotes.recover (a := 1) (h r) (TriangleWeak.drift_small r) ?_
  filter_upwards [hd,IntervalTriangle.enough,eventually_ge_atTop 4] with i hi hv hk
  rw [pow_one]
  have hu := (law i hv (enlarge i hi) (le_max_right _ _) (μ i)).2
  have hh := (abs_nonneg _).trans (HintVote.balance i hv r (F i))
  have hn := HintVote.bound i r (F i)
  have ht : 1-TriangleWeak.outcome i r (F i) ≤
      4*(1-success i (μ i) (answer i r (F i)) + TriangleWeak.drift i r) := by linarith
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith))

theorem reverse (hl : OuterLWE.Secure FreeSet.index aux)
    (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) (h : Compiled μ F) :
    TriangleWeak.Near F := by
  refine TriangleWeak.cutoff (fun _ ↦ abs_nonneg _) fun r ↦ ?_
  obtain ⟨δ,he,hd⟩ := HintPattern.uniform hl P F hf r
  have hp : negligible (fun i ↦ ENNReal.ofReal (max (δ i) 0)) := by
    simpa only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le] using he
  have ht := scaled (countBound Q) (negligible_ofReal_add (TriangleWeak.error_small r) hp)
  filter_upwards [hd,IntervalTriangle.enough,TriangleWeak.avoids (h r) ht] with i hi hv hw
  refine (TriangleWeak.finite i hv r (F i)).resolve_right fun hh ↦ ?_
  have hu := (law i hv (enlarge i hi) (le_max_right _ _) (μ i)).1
  apply not_le.mpr hw
  refine hu.trans (mul_le_mul (count_le i Q (hq i)) (add_le_add hh le_rfl) ?_ (by positivity))
  exact add_nonneg (sub_nonneg.mpr (HintVote.bound i r _)) (le_max_right _ _)

theorem compiled (hl : OuterLWE.Secure FreeSet.index aux)
    (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ Compiled μ F := by
  rw [TriangleWeak.compiled hl P F hf]
  exact ⟨forward μ hl P F hf,fun h ↦ (TriangleWeak.amplified F).mp (reverse μ hl Q hq P F hf h)⟩

theorem full_iff (hl : OuterLWE.Secure FreeSet.index aux)
    (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Compiled μ F :=
  ⟨fun h P F hf ↦ (compiled μ hl Q hq P F hf).mp (h P F hf),
    fun h P F hf ↦ (compiled μ hl Q hq P F hf).mpr (h P F hf)⟩

theorem family (hl : OuterLWE.Secure FreeSet.index aux)
    (Q : Polynomial ℕ) (hq : ∀ i, l i ≤ Q.eval i) (ha : Private μ) :
    Operational.Reusable noise ∧ Full := by
  refine ⟨Operational.interval_correct,(full_iff μ hl Q hq).mpr fun P F hf r ↦ ?_⟩
  exact ha (HintAgreement.price r P Q) _ fun i A ↦ size_bound i r P Q _ (hf i) A (hq i)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintLists
