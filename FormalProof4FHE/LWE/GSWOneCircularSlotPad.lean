import FormalProof4FHE.LWE.GSWOneCircularSlot

/-! # Restoring a band of triangular rows using one guess per larger endpoint -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Slot
open Prediction Restriction BoundedMoment

variable {q d m t : ℕ} [NeZero q] (hm : m ≤ d) (ht : t ≤ m)

def splice (b : Bits (d-m)) (g : Bits (m-t)) (i : Fin (d-t)) :=
  if h : t + i.val < m then g ⟨i.val, by omega⟩
  else b ⟨t + i.val - m, by omega⟩

def target (s : Bits d) (i : Fin (m-t)) := s ⟨t + i.val, by omega⟩

theorem splice_eq (s : Bits d) :
    splice hm ht (PartialSearch.known (Prefix.splitAt hm) s) (target hm ht s) =
      PartialSearch.known (Prefix.splitAt (ht.trans hm)) s := by
  funext i
  unfold splice
  split
  · rfl
  next hi =>
    change s ⟨m + (t + i.val - m), by omega⟩ = s ⟨t + i.val, by omega⟩
    congr 1
    exact Fin.ext (by simp; omega)

variable (a h L : ℕ) [NeZero L] (K : Exterior.Table q d → ProbComp Bool)

def simulate (b : Bits (d-m)) (X : Exterior.Table q d) (g : Bits (m-t)) :=
  Exterior.lift (ht.trans hm) a (splice hm ht b g) X

def simulated (x : Draw q d) (g : Bits (m-t)) : Draw q d :=
  (x.1, simulate hm ht a (PartialSearch.known (Prefix.splitAt hm) x.1) x.2 g)

theorem joint (χ : ProbComp (ZMod q)) :
    evalDist (Exterior.sample a (q := q) (d := d) (m := t) (χ := χ)) =
      evalDist ((fun x ↦ simulated hm ht a x (target hm ht x.1)) <$> Pair.instanceDraw d
        (d.choose 2) χ) := by
  rw [Exterior.law (ht.trans hm)]
  simp only [simulated, simulate, splice_eq]

def decode (r : ℕ) (b : Bits (d-m)) (X : Exterior.Table q d) : ProbComp (Bits d) := do
  let g ← $ᵗ Bits (m-t)
  let i ← $ᵗ Index h L
  Span.recover r (answer a h K i (simulate hm ht a b X g)) Query.basis

def solve (r : ℕ) := PartialSearch.project (Prefix.splitAt hm) (decode hm ht a h L K r)

noncomputable def average (x : Draw q d) :=
  expectation ($ᵗ Bits (m-t)) fun g ↦ expectation ($ᵗ Index h L) fun i ↦
    (corr a h K (simulated hm ht a x g) i)^2

variable (χ : ProbComp (ZMod q))
local notation "P" => Pair.instanceDraw d (d.choose 2) χ

theorem bound (r : ℕ) :
    expectation P (average hm ht a h L K) ≤ d / (2:ℝ)^r +
      (4 * 2^r : ℝ) * RandomCheck.score (solve hm ht a h L K r) χ := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (PartialSearch.project_le (Prefix.splitAt hm) χ (decode hm ht a h L K r)) (by positivity)))
  unfold PartialSearch.success
  rw [← expectation_const_mul, ← expectation_const P ((d:ℝ) / 2^r), ← expectation_add]
  refine Span.mono_E _ fun x ↦ ?_
  simp only [average, decode]
  rw [← RandomCheck.indicator, Span.bind_E, ← expectation_const_mul,
    ← expectation_const ($ᵗ Bits (m-t)) ((d:ℝ) / 2^r), ← expectation_add]
  refine Span.mono_E _ fun g ↦ ?_
  rw [Span.bind_E, ← expectation_const_mul, ← expectation_const ($ᵗ Index h L) ((d:ℝ) / 2^r),
    ← expectation_add]
  simp only [RandomCheck.indicator]
  exact Span.mono_E _ fun i ↦ Span.recovery_bound r
    (answer a h K i (simulated hm ht a x g).2) (Query.form x.1) Query.basis x.1 (Query.form_basis x.1)

end FormalProof4FHE.LWE.GSWOneCircular.Slot
