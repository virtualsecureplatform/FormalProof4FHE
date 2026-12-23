module

public import FormalProof4FHE.TFHE.PBSGateCheck
public import FormalProof4FHE.TFHE.PBSPrimitive
public import FormalProof4FHE.TFHE.PBSGates
public import FormalProof4FHE.TFHE.PBSRenewal

@[expose] public section

/-! Stock two-input noise laws and the extracted output phase. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

namespace Gates

variable (p : Params) (g : Gate) (s : Setup p) (f : Backend p) (rows : RowLaws p)
  (center : ℤ) (lut : LUT) (x : Tape p) {u : ℕ}

/-- The input proxy is bookkeeping. Changing it has no effect on the
words of the ciphertext or either evaluation key. -/
def setup : Setup (params p g) :=
  ⟨s.key, s.suffixKey, s.small, s.prefixMask, s.suffixMask, s.switchMask, s.ringMask⟩

def rowLaws : RowLaws (params p g) := ⟨rows.ks, rows.br⟩

def incoming := g.inputLaw (params p g) rfl rows.br

def engine : Backend (params p g) := fun i a => f i ⟨a.mask, a.key, a.body⟩

theorem engine_ok (h : Bounded s f u) : Bounded (setup p g s) (engine p g f) u :=
  fun i a => h i ⟨a.mask, a.key, a.body⟩

theorem law_eq : samplingLaw (params p g) (incoming p g rows).measure (rowLaws p g rows) =
    samplingLaw p (g.distribution p rows.br) rows := by
  apply congrArg (fun ν => Measure.pi (ι := Slot p) (α := fun _ => ℝ) ν)
  funext k
  rcases k with _ | (_|_) <;> rfl

theorem words_eq : words (p := params p g) x = words (p := p) x := by
  funext k
  rcases k with _ | (_|_) <;> rfl

variable (e : Errors p)

/-- The same low switch, including the actual switching table. -/
theorem state_eq : (setup p g s).switchedState center e = s.switchedState center e := by
  have h₁ : lowInput ((setup p g s).input center e) = lowInput (s.input center e) := by
    funext k
    cases k <;> rfl
  have h₂ : (setup p g s).rows e = s.rows e := by
    funext i r j k
    cases k <;> rfl
  unfold Setup.switchedState
  rw [h₁, h₂]
  rfl

theorem mask_eq : maskPass (setup p g s) = maskPass s := by
  have he : ∀ v : Errors (params p g), (setup p g s).switchedState 0 v =
      s.switchedState 0 v := fun v => state_eq p g s 0 v
  simp only [maskPass, Setup.address, he]
  rfl

theorem addr_eq : (setup p g s).address center e =
    ⟨(s.address center e).mask, s.key, (s.address center e).body⟩ := by
  simp only [Setup.address, state_eq]
  rfl

theorem acc_eq : (setup p g s).acc (engine p g f) center e lut = s.acc f center e lut := by
  simp only [Setup.acc, addr_eq]
  rfl

theorem term_eq (hu : Bounded s f u) (i : Fin p.n) (j : Fin 1025) :
    ((setup p g s).rotation (engine p g f) center e lut
      (engine_ok p g s f hu)).data.term (i,j) = (s.rotation f center e lut hu).data.term (i,j) := by
  simp only [RotationData.term, RingSteps.data, Setup.rotation, Setup.diff, acc_eq, addr_eq]
  rfl

def projectionSum (hu : Bounded s f u) : ℝ :=
  ∑ i, ∑ j, ((s.rotation f center e lut hu).data).term (i,j)

/-- A single joint event. The switched address or the extracted
phase may go out of range. The mask and projection events will
be charged separately, without conditioning the row laws on them. -/
theorem conditional {q : ℚ} {d : ℕ} {bit : Bool} (hu : Bounded s f u)
    (hp : valid (params p g) = true)
    (ha : fits 43 (lowRadius (params p g)) (addressProxy (params p g)) = true)
    (ho : fits 43 (outputBudget p u q (1/d)) (outputProxy p) = true)
    (hw : Window lut center bit) (hm : maskPass s = true) :
    (samplingLaw p (g.distribution p rows.br) rows).real
      {x | ¬ Within (extracted s.highKey (s.acc f center (words x) lut p.n)).val
          (encodeWord bit) (1/(d:ℝ)) ∧
        |projectionSum p s f center lut (words x) hu| < (q:ℝ)} ≤ 1/2^43 := by
  let v := incoming p g rows
  let t := (setup p g s).run (engine p g f) center lut v hp
    (engine_ok p g s f hu) (rowLaws p g rows)
  have hm' : ∀ x, maskOK (params p g) (List.ofFn (t.noise.addr x).mask) = true := by
    intro x
    change maskOK _ (List.ofFn ((setup p g s).address center (words x)).mask) = true
    rw [fixed_mask]
    exact (mask_eq p g s).trans hm
  have hb := rows_at (allowance := q) (radius := 1/d) ha ho t.noise hm'
  rw [← law_eq p g rows]
  refine (measureReal_mono ?_).trans hb
  rintro x ⟨hbad,hq⟩
  constructor
  · by_contra! h
    -- The center is exact, since both input errors are part of the law.
    have he : Within ((t.toLookup hp).word x).val (encodeWord bit) (1/(d:ℝ)) := by
      have hc := Lookup.close (model := t.noise) (center := center) (e := 0) (d := d)
        (bit := bit) (lut := lut)
      rw [add_zero center] at hc
      simp only [add_zero, Int.cast_zero, zero_div] at hc
      have ho' := h.2
      push_cast at ho'
      exact hc (t.toLookup hp) hp x hw h.1 ho'
    apply hbad
    change Within (extracted (setup p g s).highKey ((setup p g s).acc (engine p g f)
      center (words (p := params p g) x) lut (params p g).n)).val _ _ at he
    rw [words_eq p g, acc_eq] at he
    exact he
  · change |projectionSum (params p g) (setup p g s) (engine p g f) center lut
      (words (p := params p g) x) (engine_ok p g s f hu)| < _
    rw [words_eq p g]
    refine lt_of_eq_of_lt (congrArg abs ?_) hq
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact term_eq p g s f center lut _ hu i j

end Gates
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
