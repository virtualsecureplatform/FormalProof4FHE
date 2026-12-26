module

public import FormalProof4FHE.TFHE.PBSGateRows
public import FormalProof4FHE.TFHE.PBSGateLaw

@[expose] public section

/-! One-call stock gate correctness. The bit and the strict phase
radius share a single failure event, including wrong LUT addresses.
This theorem also allows an arbitrary fixed second mask. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

namespace Gates

variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock) {l : Limits}

theorem fixed_check : fixed.check g = true := by cases g <;> decide +kernel
theorem sampled_check : Gates.sampled.check g = true := by cases g <;> decide +kernel

/-- Phase after the native switch, blind rotation and extraction of
coefficient zero. The radius in `Within` is a circular distance in turns. -/
def phase (x : Errors stock) : Word :=
  extracted s.highKey (Native.accumulator (t.library stock) s (g.center a b) x positive)

def failure (x : Errors stock) (radius : ℝ) : Prop :=
  Native.execute (t.library stock) s (g.center a b) x positive ≠ g.truth a b ∨
    ¬ Within (phase t g a b s x).val (encodeWord (g.truth a b)) radius

def projected (x : Errors stock) :=
  projectionSum stock s (backend t s) (g.center a b) positive x (bounded t s)

theorem failure_iff (x : Errors stock) {d : ℕ} (hd : 8 < d) :
    failure t g a b s x (1/(d:ℝ)) ↔
      ¬ Within (extracted s.highKey
        (s.acc (backend t s) (g.center a b) x positive stock.n)).val
        (encodeWord (g.truth a b)) (1/(d:ℝ)) := by
  rw [failure, Native.execute, Native.decryptAcc_eq, phase,
    Native.accumulator_eq _ _ admissible (by decide +kernel) (by decide +kernel),
    ← (t.library stock).accumulator_eq s admissible (accuracy t) Projected.allowance,
    Numerical.accumulator_eq]
  exact ⟨fun h hc => h.elim (fun hn => hn (hc.sign hd)) (fun hn => hn hc), Or.inr⟩

def rowEvent (l : Limits) (x : Errors stock) :=
  FitsKey l s ∧ maskPass s = true ∧ failure t g a b s x (1/(l.d:ℝ)) ∧
    |projected t g a b s x| < (l.rounding:ℝ)

theorem row_tail (ok : l.check g = true) :
    (samplingLaw stock (g.distribution stock rows.br) rows).real
      {x | rowEvent t g a b s l (words x)} ≤ 1/2^43 := by
  by_cases hk : FitsKey l s
  · by_cases hm : maskPass s = true
    · simp only [Limits.check, Bool.and_eq_true, decide_eq_true_eq] at ok
      refine (measureReal_mono ?_).trans
        (conditional stock g s _ rows (g.center a b) positive (hk.bounded t)
          ok.1.1.2 ok.1.2 ok.2 (g.window a b) hm)
      rintro x ⟨_,_,bad,small⟩
      exact ⟨(failure_iff t g a b s _ ok.1.1.1).mp bad, small⟩
    · simp [rowEvent, hm]
  · simp [rowEvent, hk]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem rotation_tail (hk : FitsKey l s) (src : WordSource μ (g.distribution stock rows.br) rows)
    (m : MaskSource μ) (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | (l.rounding:ℝ) ≤ |projected t g a b (drawSetup g s y (m.draw ω))
      (values (src.draw ω))|} ≤ 1/2^43 := by
  let event (u : Setup stock) (x : WordTape stock) :=
    (l.rounding:ℝ) ≤ |projected t g a b u (values x)|
  refine uniform_bound m.joint src.joint.aemeasurable hi
    (fun v x => event (drawSetup g s y v) x) (by norm_num) ?_
  intro x
  rw [mean g s y (fun u => flag (event u x))]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  let p := Trial.mk t (combined g s y v) (g.center a b) (values x) positive
  exact p.projection_at (l := l) ⟨hk.low, hk.high⟩

/-- The fourth quarter of 2⁻⁴¹ remains available for exceptional
secrets. No independence between failure events is required. -/
theorem bound (ok : l.check g = true) (hk : FitsKey l s)
    (src : WordSource μ (g.distribution stock rows.br) rows) (m : MaskSource μ)
    (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | failure t g a b (drawSetup g s y (m.draw ω)) (values (src.draw ω))
      (1/(l.d:ℝ))} ≤ 3/2^43 := by
  have hr := src.randomSetup (bits := 43) m.draw m.joint.aemeasurable hi (drawSetup g s y)
    (fun u => rowEvent t g a b u l) (fun u => row_tail t g a b u rows ok)
  have hm := mask_tail g s y m
  have hp := rotation_tail t g a b s rows y hk src m hi
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hm ((measureReal_union_le _ _).trans (add_le_add hr hp))).trans (by norm_num)))
  intro ω bad
  let u := drawSetup g s y (m.draw ω)
  by_cases h : maskPass u = true
  · right
    rcases lt_or_ge |projected t g a b u (values (src.draw ω))| (l.rounding:ℝ) with he|he
    · exact Or.inl ⟨⟨hk.low,hk.high⟩, h, bad, he⟩
    · exact Or.inr he
  · exact Or.inl h

end Gates
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
