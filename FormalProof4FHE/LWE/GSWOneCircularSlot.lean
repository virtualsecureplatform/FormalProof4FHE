import FormalProof4FHE.LWE.GSWOneCircularExteriorGuess

/-! # Invariance of an individual parity probe after erasing the internal products -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Slot
open Prediction Recycle High Exterior BinaryGuessCheck

abbrev Index (h L : ℕ) := Fin (h.choose 2 + 1) × Fin L
abbrev Draw (q d : ℕ) := Bits d × Exterior.Table q d

variable {q d : ℕ} [NeZero q] (a m h : ℕ)
local notation "N" => d.choose 2

def tape (s : Bits d) : Vec q N :=
  fun i ↦ if i.val < m.choose 2 then offset s i else 0

omit [NeZero q] in
theorem translate (s : Bits d) (j k : ℕ) (hj : m.choose 2 ≤ j) (hh : m.choose 2 ≤ h.choose 2)
    (z : Vec q N) (w : ZMod q) :
    noise a h j k (z + tape m s) w = inside a m s + noise a h j k z w := by
  funext i
  by_cases hi : i.val < m.choose 2
  · have hn : i.val ≠ j := by omega
    have hl : i.val < min j (h.choose 2) := by omega
    have he := congrFun (High.absorb (q := q) a s z) i
    simpa [noise, hn, inside, tape, High.shift, hi, hl, Nat.lt_succ_of_lt i.isLt] using he
  · simp [noise, inside, tape, hi, High.shift]

variable (K : Exterior.Table q d → ProbComp Bool)

theorem check_law (x : Draw q d) (j k : ℕ) (hj : m.choose 2 ≤ j)
    (hh : m.choose 2 ≤ h.choose 2) (u : Bits d) (b : Bool) :
    evalDist (Query.checkBit a K h j k u b (remove a m x).2) =
      evalDist (Query.checkBit a K h j k u b x.2) := by
  unfold Query.checkBit Query.probe
  let E := Equiv.addRight (tape (q := q) m x.1)
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  refine evalDist_bind_congr' _ fun w ↦ ?_
  simp only [E, Equiv.coe_addRight, translate a m h x.1 j k hj hh, Query.changeMask, remove,
    ← add_assoc, sub_add_cancel]

variable {L : ℕ}

def answer (i : Index h L) (X : Exterior.Table q d) (v : Fin d → Span.F₂) :=
  tester true (Query.checkBit a K h i.1.val i.2.val ((Query.vectors d).symm v)) X

noncomputable def corr (x : Draw q d) (i : Index h L) :=
  Span.bias (answer a h K i x.2) (Query.form x.1)

def late (m : ℕ) (i : Index h L) := m.choose 2 ≤ i.1.val

theorem invariant (x : Draw q d) (i : Index h L) (hi : late h m i) :
    corr a h K (remove a m x) i = corr a h K x i := by
  have hh : m.choose 2 ≤ h.choose 2 := hi.trans (Nat.le_of_lt_succ i.1.isLt)
  unfold corr Span.bias
  apply BoundedMoment.expectation_congr_evalDist
  refine evalDist_bind_congr' _ fun v ↦ ?_
  refine evalDist_map_eq_of_evalDist_eq ?_ _
  unfold answer tester
  refine evalDist_bind_congr' _ fun b ↦ ?_
  exact SharedRandomness.evalDist_bind_eq_of_evalDist_eq (check_law a m h K x _ _ hi hh _ b) _

end FormalProof4FHE.LWE.GSWOneCircular.Slot
