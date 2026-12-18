module

public import FormalProof4FHE.TFHE.PBSProjected
public import FormalProof4FHE.TFHE.PBSTwiddles

@[expose] public section

/-! Stock 7×2, 3×6 subset PBS with the finite packed transform.
All error words can be discrete. No accumulated error law is specified. -/

open MeasureTheory ProbabilityTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Projected

open Words Words.Fourier Words.Fourier.Stockham

noncomputable section

theorem accepted : check stock 49200 = true := by decide +kernel
theorem admissible : valid stock = true := by decide +kernel

theorem allowance : Caps stock (1/2^45) 0 48 .nearest :=
  caps_of_check (by decide +kernel)

variable (t : Twiddles)

theorem accuracy : Accurate (t.library stock) (1/2^45) .nearest :=
  t.accurate admissible (by decide +kernel) .nearest

def backend (s : Setup stock) := ((t.library stock).numerical s (accuracy t) allowance).backend

theorem bounded (s : Setup stock) : Bounded s (backend t s) 49200 :=
  ((t.library stock).numerical s (accuracy t) allowance).bounded s (by decide +kernel)

theorem execute (s : Setup stock) (center : ℤ) (x : Errors stock) (lut : LUT) :
    Native.execute (t.library stock) s center x lut =
      s.evaluate (backend t s) center x lut := by
  rw [Native.execute_eq _ _ admissible (by decide +kernel) (by decide +kernel),
    ← (t.library stock).execute_eq s admissible (accuracy t) allowance, Numerical.execute_eq]
  rfl

def fresh (rows : RowLaws stock) := InputLaw.sampled stock rows.br (by decide +kernel)

variable {lut : LUT} {center : ℤ} {bit : Bool}

/-- For a fixed setup the low-mask check is deterministic. -/
theorem fixed41 (rows : RowLaws stock) (s : Setup stock)
    (hw : checkWindow lut center bit = true) (hm : maskPass s = true)
    (l : Moments (samplingLaw stock rows.br.measure rows)
      (projection (fun x => path (backend t) (bounded t) center lut s (words x)))) :
    (samplingLaw stock rows.br.measure rows).real
      {x | Native.execute (t.library stock) s center (words x) lut ≠ bit} ≤ 1 / 2^41 := by
  simp only [execute]
  exact sampled accepted admissible (fresh rows) rows s _ (bounded t s)
    ((checkWindow_iff _ _ _).mp hw) hm l

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A single conventional programmable bootstrap, including the probability
of an exceptional mask. The projection budget is on the joint experiment. -/
theorem stock40 (rows : RowLaws stock) (src : WordSource μ rows.br.measure rows)
    (seed : Ω → A) (hs : AEMeasurable seed μ) (hi : IndepFun seed src.draw μ)
    (setup : A → Setup stock) (hw : checkWindow lut center bit = true)
    (hm : MaskLaw μ (setup ∘ seed))
    (l : Moments μ (projection (fun ω =>
      path (backend t) (bounded t) center lut (setup (seed ω)) (values (src.draw ω))))) :
    μ.real {ω | Native.execute (t.library stock) (setup (seed ω)) center
      (values (src.draw ω)) lut ≠ bit} ≤ 1 / 2^40 := by
  simp only [execute]
  exact random accepted admissible rfl rfl (fresh rows) rows src seed hs hi setup
    (backend t) (bounded t) ((checkWindow_iff _ _ _).mp hw) hm l

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Projected
