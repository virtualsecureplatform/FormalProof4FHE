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

/-- The actual finite network satisfies a smaller stage tolerance
than the public local contract. Its transform bound dominates the
single and six-row dot products. Keep the exact integer conversion. -/
theorem stock_accuracy : Accurate (t.library stock) (transformError stageTol) .nearest := by
  have ht : 0 ≤ stageTol := by norm_num [stageTol]
  refine ⟨transformError_nonneg ht, ?_, ?_⟩
  · intro key mask hk hm j
    let q := t.ideal.singleCall stock .nearest key mask j
    have hr := q.range (L := 1) (fun _ => by simpa using hk) (fun _ => hm) (by simp) (by simp)
    change |t.ideal.decode (t.ideal.single key mask) j| ≤ 2^51 at hr
    change Nonempty (Approx _ _ _ _ _ _ (rawConvert _) _)
    rw [t.single_eq hk hm, rawConvert_eq hr]
    have hq := q.approx_of (L := 1) ht
      (fun _ => t.ideal.encode_at le_rfl key) (fun _ => t.ideal.encode_at le_rfl mask)
      (t.ideal.decode_at le_rfl (t.ideal.single key mask) j) le_rfl
      (by norm_num [dotError, dotTol, transformError, growth, stageTol])
      (fun _ => by simpa using hk) (fun _ => hm) (by simp) (by simp)
    rw [Nat.cast_one] at hq
    exact ⟨hq⟩
  · intro a b ha hb j
    let q := t.ideal.batchCall .nearest a b j
    have hn : Fintype.card (Row stock) ≤ 62 := by norm_num [Row,stock,tfhepp]
    have hl : Fintype.card (Row stock) * maxDigit stock ≤ 1023 := by
      norm_num [Row,stock,tfhepp,maxDigit]
    have hr := q.range ha hb hn hl
    change |t.ideal.decode (t.ideal.batch a b) j| ≤ 2^51 at hr
    change Nonempty (Approx _ _ _ _ _ _ (rawConvert _) _)
    rw [t.batch_eq (d := 45) admissible (by decide +kernel) ha hb, rawConvert_eq hr]
    exact ⟨q.approx_of ht
      (fun i => t.ideal.encode_at le_rfl (a i)) (fun i => t.ideal.encode_at le_rfl (b i))
      (t.ideal.decode_at le_rfl (t.ideal.batch a b) j) le_rfl
      (by norm_num [dotError, dotTol, transformError, growth, stageTol, Row, stock, tfhepp])
      ha hb hn hl⟩

theorem stock_caps : Caps stock (transformError stageTol) 0 17 .nearest := by
  constructor <;> norm_num [Fourier.allowance, Conversion.radius, transformError, growth,
    stageTol, stock, tfhepp, maxDigit]

theorem stock_bounded (s : Setup stock) : Bounded s (backend t s) 17425 :=
  ((t.library stock).numerical s (stock_accuracy t) stock_caps).bounded s (by decide +kernel)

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
