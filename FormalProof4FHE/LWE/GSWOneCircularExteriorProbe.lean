import FormalProof4FHE.LWE.GSWOneCircularExterior

/-! # Mean-square parity correlation after public processing of the exterior table -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Exterior
open Prediction BoundedMoment

abbrev Table (q d : ℕ) := BatchTranscript (ZMod q) d (d.choose 2)

variable {q d m : ℕ} [NeZero q] (hm : m ≤ d) (a : ℕ) (χ : ProbComp (ZMod q))
  (K : Table q d → ProbComp Bool) (h L : ℕ) [NeZero L]
  (F : Bits (d-m) → Table q d → ProbComp (Table q d))

def process (x : Bits d × Table q d) :=
  F (PartialSearch.known (Prefix.splitAt hm) x.1) x.2

def decode (r : ℕ) (b : Bits (d-m)) (X : Table q d) :=
  F b (lift hm a b X) >>= Query.solver a K h L r

def solve (r : ℕ) := PartialSearch.project (Prefix.splitAt hm) (decode hm a K h L F r)

noncomputable def square (x : Bits d × Table q d) :=
  expectation (process hm F x) (fun X ↦ (Query.correlation a K h L (x.1,X))^2)

noncomputable def energy := expectation (sample a χ d m) (square hm a K h L F)

theorem nonneg : 0 ≤ energy hm a χ K h L F := by
  unfold energy square expectation
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))

theorem bound (r : ℕ) :
    energy hm a χ K h L F ≤ d / (2:ℝ)^r +
      (4 * 2^r : ℝ) * RandomCheck.score (solve hm a K h L F r) χ := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (PartialSearch.project_le (Prefix.splitAt hm) χ (decode hm a K h L F r)) (by positivity)))
  unfold energy PartialSearch.success
  rw [expectation_congr_evalDist (law hm a χ), expectation_map, ← expectation_const_mul,
    ← expectation_const (Pair.instanceDraw d (d.choose 2) χ) ((d:ℝ) / 2^r), ← expectation_add]
  refine Span.mono_E _ fun x ↦ ?_
  simp only [square, process, decode]
  rw [← RandomCheck.indicator, Span.bind_E, ← expectation_const_mul]
  simp only [RandomCheck.indicator]
  let P := F (PartialSearch.known (Prefix.splitAt hm) x.1)
    (lift hm a (PartialSearch.known (Prefix.splitAt hm) x.1) x.2)
  rw [← expectation_const P ((d:ℝ) / 2^r), ← expectation_add]
  exact Span.mono_E _ fun X ↦ Span.recovery_bound r (Query.predictor a K h L X)
    (Query.form x.1) Query.basis x.1 (Query.form_basis x.1)

end FormalProof4FHE.LWE.GSWOneCircular.Exterior
