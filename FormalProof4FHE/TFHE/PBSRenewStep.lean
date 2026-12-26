module

public import FormalProof4FHE.TFHE.PBSRenewInput

@[expose] public section

/-! Stock PBS with an incoming phase displacement and signed mask bound.
The projection and digit energy exceptions are bounded at fixed error
words. The compensated row tail is bounded at fixed masks. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators
noncomputable section

variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock) {l : Limits}


def budget (p : Params) : ℚ := switchRadius p +
  (((halfStep (p.lowBits - 11) : ℚ) + 1/2) / 2^p.lowBits + 1232/65536) + 1/21

theorem address_ok : fits 43 (budget (params stock g)) (addressProxy (params stock g)) = true := by
  cases g <;> decide +kernel

section
variable {p : Params} {u : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω]

theorem shifted_rows (e : ℤ) (he : |(e:ℝ)/2^32| ≤ 1/21) {bits : ℕ} {allowance radius : ℚ} (haOK : fits bits (budget p) (addressProxy p) = true)
    (good : Ω → Prop)
    (m : NoiseModel p u μ)
    (mask : ∀ ω, |∑ i, (m.addr ω).term i| ≤ 1232/65536)
    (hout : μ.real {ω | 1/8 - (outputBudget p u allowance radius : ℝ) ≤
      |m.br.partialSum (brTerms p) ω| ∧ good ω} ≤ 1/2^(bits+2) + 1/2^(bits+2))
    : μ.real {ω | (1/8 ≤ |m.addressError ω + (e:ℝ)/2^32| ∨ (radius:ℝ) ≤ |m.outputError ω|) ∧
      |∑ i, projection m.rotation i ω| < (allowance:ℝ) ∧ good ω} ≤ 1 / 2^bits := by
  have ha : μ.real {ω | 1/8 ≤ |m.addressError ω + (e:ℝ)/2^32|} ≤
      1 / 2^(bits + 2) + 1 / 2^(bits + 2) := by
    simp only [NoiseModel.addressError, add_assoc]
    refine bothSigns haOK ?_ m.ks.finish ?_
    · rw [NNReal.coe_add, NNReal.coe_mul, m.input_eq]; simp [addressProxy]
    intro ω
    unfold budget
    push_cast
    rw [← add_assoc]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (switchError_le _) ?_)) he)
    have h := add_le_add (modSwitch_remainder (m.addr ω)) (mask ω)
    have ht := abs_add_le (modSwitchError (m.addr ω) - ∑ i, (m.addr ω).term i) (∑ i, (m.addr ω).term i)
    rw [sub_add_cancel] at ht
    exact ht.trans h
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add ha hout).trans (by rw [pow_add]; exact le_of_eq (by ring))))
  rintro ω ⟨h|h,he,hg⟩
  · exact Or.inl h
  refine Or.inr ⟨?_,hg⟩
  have h1 := rotation_remainder (m.rotation ω)
  rw [Fintype.sum_prod_type] at h1
  change |rotationError (m.rotation ω) - ∑ i, projection m.rotation i ω| ≤ _ at h1
  unfold outputBudget
  push_cast
  unfold NoiseModel.outputError at h
  have h2 := abs_sub_abs_le_abs_sub (rotationError (m.rotation ω)) (∑ i, projection m.rotation i ω)
  linarith [abs_add_le (m.br.partialSum (brTerms p) ω) (rotationError (m.rotation ω))]

end
variable {both : Bool} (e : ℤ) (freshBoth : Bool)
theorem restricted (he₀ : |(e:ℝ)/2^32| ≤ 1/21) {q : ℚ} {d : ℕ} {bit : Bool} {u : ℕ}
    (center : ℤ) (lut : LUT) (hu : Bounded s (backend t s) u)
    (hp : valid (params stock g) = true)
    (ha : fits 43 (budget (params stock g)) (addressProxy (params stock g)) = true)
    (ho : fits 43 (outputBudget stock u q (1/d)) (proxyFor both) = true)
    (hw : Window lut (center-e) bit) (hm : pass s) :
    (samplingLaw stock (input g rows freshBoth).measure rows).real
      {x | ¬ Within (extracted s.highKey (s.acc (backend t s) center (words x) lut stock.n)).val
          (encodeWord bit) (1/(d:ℝ)) ∧
        |projectionSum stock s (backend t s) center lut (words x) hu| < (q:ℝ) ∧
          ¬ Energy.over s t center lut both (words x)} ≤ 1/2^43 := by
  let p := stock
  let f := backend t s
  let v := input g rows freshBoth
  let run := (setup p g s).run (engine p g f) center lut v hp
    (engine_ok p g s f hu) (rowLaws p g rows)
  have hm' : ∀ x, |∑ i, (run.noise.addr x).term i| ≤ 1232/65536 := by
    intro x
    change |∑ i, ((setup p g s).address center (words x)).term i| ≤ _
    rw [words_eq p g x, addr_eq, fixed_mask]
    have hh := terms s hm
    simp only [AddressData.term, AddressData.res, Setup.address, params] at hh ⊢
    exact hh
  have he (x : Tape stock) : run.noise.br.partialSum (brTerms p) x =
      Energy.sum (Energy.weight s t center lut) Energy.noise (brTerms stock) x := by
    change 0 + (∑ j ∈ Finset.range (brTerms p), run.br.weight j x *
      quantize 32 (x (ringSlot j ()))) = _
    rw [zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    have hm : (setup p g s).multiplier (engine p g f) center lut
        (words (p := params p g) x) i = s.multiplier f center lut (words x) i := by
      simp only [Setup.multiplier, Setup.diff, words_eq, acc_eq, addr_eq]
      rfl
    exact congrArg (fun z : ℤ => (z:ℝ) * Energy.noise i x) hm
  have : IsProbabilityMeasure v.measure := v.prob
  have hc : (samplingLaw (params p g) v.measure (rowLaws p g rows)).real
      {x | 1/8 - (outputBudget (params p g) u q (1/d) : ℝ) ≤
        |run.noise.br.partialSum (brTerms (params p g)) x| ∧
        ¬ Energy.over s t center lut both (words (p := stock) x)} ≤ 1/2^45 + 1/2^45 := by
    refine (measureReal_mono ?_).trans (show
      (samplingLaw (params p g) v.measure (rowLaws p g rows)).real {x |
        1/8 - (outputBudget stock u q (1/d) : ℝ) ≤
          |Energy.sum (Energy.weight s t center lut) Energy.noise (brTerms stock) x| ∧
          ¬ Energy.over s t center lut both (words (p := stock) x)} ≤ 1/2^45 + 1/2^45 from ?_)
    · rintro x ⟨hx,hy⟩
      refine ⟨?_,hy⟩
      rw [← he x]
      exact hx
    · unfold v
      rw [in_eq g rows freshBoth]
      exact Energy.controlled s t center lut _ rows ho
  have hb := shifted_rows e he₀ (allowance := q) (radius := 1/d) ha
    (fun x : Tape (params p g) => ¬ Energy.over s t center lut both (words (p := stock) x))
    run.noise hm' hc
  rw [← in_eq g rows freshBoth]
  refine (measureReal_mono ?_).trans hb
  rintro x ⟨hbad,hq,hgood⟩
  refine ⟨?_,?_,hgood⟩
  · by_contra! h
    have he : Within ((run.toLookup hp).word x).val (encodeWord bit) (1/(d:ℝ)) := by
      have hc := Lookup.close (model := run.noise) (center := center-e) (e := e) (d := d)
        (bit := bit) (lut := lut)
      rw [sub_add_cancel] at hc
      have ho' := h.2
      push_cast at ho'
      exact hc (run.toLookup hp) hp x hw h.1 ho'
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


def bad (x : Errors stock) (r : ℝ) :=
  ¬ Within (extracted s.highKey (s.acc (backend t s) (g.center a b + e) x positive stock.n)).val
    (encodeWord (g.truth a b)) r

def proj (x : Errors stock) :=
  projectionSum stock s (backend t s) (g.center a b + e) positive x (bounded t s)

def limitedEvent (both : Bool) (l : Limits) (x : Errors stock) :=
  FitsKey l s ∧ pass s ∧ bad t g a b s e x (1/(l.d:ℝ)) ∧
    |proj t g a b s e x| < (l.rounding:ℝ) ∧ ¬ Energy.over s t (g.center a b + e) positive both x

theorem limited_tail (he : |(e:ℝ)/2^32| ≤ 1/21) (ok : l.checkMode both g = true) :
    (samplingLaw stock (input g rows freshBoth).measure rows).real
      {x | limitedEvent t g a b s e both l (words x)} ≤ 1/2^43 := by
  by_cases hk : FitsKey l s
  · by_cases hm : pass s
    · simp only [Limits.checkMode, Bool.and_eq_true, decide_eq_true_eq] at ok
      refine (measureReal_mono ?_).trans
        (restricted (bit := g.truth a b) t g s rows e freshBoth he (g.center a b + e) positive (hk.bounded t)
          ok.1.1.2 (address_ok g) ok.2 (by rw [add_sub_cancel_right]; exact g.window a b) hm)
      rintro x ⟨_,_,bad,small⟩
      exact ⟨bad, small⟩
    · simp [limitedEvent, hm]
  · simp [limitedEvent, hk]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem rotation_tail (hk : FitsKey l s) (src : WordSource μ (input g rows freshBoth).measure rows)
    (m : MaskSource μ) (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | (l.rounding:ℝ) ≤ |proj t g a b (drawSetup g s y (m.draw ω)) e
      (values (src.draw ω))|} ≤ 1/2^43 := by
  let event (u : Setup stock) (x : WordTape stock) :=
    (l.rounding:ℝ) ≤ |proj t g a b u e (values x)|
  refine uniform_bound m.joint src.joint.aemeasurable hi
    (fun v x => event (drawSetup g s y v) x) (by norm_num) ?_
  intro x
  rw [mean g s y (fun u => flag (event u x))]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  let p := Trial.mk t (combined g s y v) (g.center a b + e) (values x) positive
  exact p.projection_at (l := l) ⟨hk.low, hk.high⟩

theorem energy_tail (has : both = true → ActiveKey s)
    (src : WordSource μ (input g rows freshBoth).measure rows)
    (m : MaskSource μ) (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | Energy.over (drawSetup g s y (m.draw ω)) t (g.center a b + e) positive both
      (values (src.draw ω))} ≤ 1/2^44 := by
  let event (u : Setup stock) (x : WordTape stock) :=
    Energy.over u t (g.center a b + e) positive both (values x)
  refine uniform_bound m.joint src.joint.aemeasurable hi
    (fun v x => event (drawSetup g s y v) x) (by norm_num) ?_
  intro x
  rw [mean g s y (fun u => flag (event u x))]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  let p := Trial.mk t (combined g s y v) (g.center a b + e) (values x) positive
  cases both with
  | false =>
    simpa only [event, Energy.over, Bool.false_eq_true, false_and, or_false] using p.energy_tail
  | true =>
    refine le_trans (b := 𝔼 R, (flag (energyBad (withRing p.s R) p.t p.center p.lut p.x) +
      flag (bodyBad (withRing p.s R) p.t p.center p.lut p.x))) ?_ ?_
    · apply Finset.expect_le_expect
      intro R _
      by_cases h : event (withRing p.s R) x
      · rw [flag_true h]
        rcases h with h|⟨_,h⟩
        · exact (flag_true h).symm.le.trans (le_add_of_nonneg_right (flag_nonneg _))
        · exact (flag_true h).symm.le.trans (le_add_of_nonneg_left (flag_nonneg _))
      · rw [flag_false h]
        exact add_nonneg (flag_nonneg _) (flag_nonneg _)
    · rw [Finset.expect_add_distrib]
      exact (add_le_add p.mask_energy45 (p.body_energy45 (has rfl))).trans (by norm_num)

theorem energy_bound (he : |(e:ℝ)/2^32| ≤ 1/21) (ok : l.checkMode both g = true) (hk : FitsKey l s)
    (has : both = true → ActiveKey s)
    (src : WordSource μ (input g rows freshBoth).measure rows) (m : MaskSource μ)
    (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | bad t g a b (drawSetup g s y (m.draw ω)) e (values (src.draw ω))
      (1/(l.d:ℝ))} ≤ 7/2^44 := by
  have hr := src.randomSetup (bits := 43) m.draw m.joint.aemeasurable hi (drawSetup g s y)
    (fun u => limitedEvent t g a b u e both l) (fun u => limited_tail t g a b u rows e freshBoth he ok)
  have hm := signed_tail g s y m
  have hd := energy_tail t g a b s rows y e freshBoth has src m hi
  have hp := rotation_tail t g a b s rows y e freshBoth hk src m hi
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hm ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add hd hr)) hp))).trans (by norm_num)))
  intro ω bad
  let u := drawSetup g s y (m.draw ω)
  by_cases h : pass u
  · right
    rcases lt_or_ge |proj t g a b u e (values (src.draw ω))| (l.rounding:ℝ) with he|he
    · exact Or.inl (or_iff_not_imp_left.mpr fun hn => ⟨⟨hk.low,hk.high⟩, h, bad, he, hn⟩)
    · exact Or.inr he
  · exact Or.inl h



theorem mode_source (he : |(e:ℝ)/2^32| ≤ 1/21) (ok : l.checkMode both g = true) (hk : FitsKey l s)
    (has : both = true → ActiveKey s)
    {d : Ω → Samples} (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | bad t g a b (drawSetup g s y (m.draw ω)) e
      (values (tape g freshBoth (d ω))) (1/(l.d:ℝ))} ≤ 7/2^44 := by
  have (i : Slot stock) : IsProbabilityMeasure (wordLaw (input g rows freshBoth).measure rows i) := by
    have := (input g rows freshBoth).prob
    exact (Measure.isProbabilityMeasure_map_iff (toWord_measurable _).aemeasurable).mpr inferInstance
  have h := inputs g rows freshBoth hd
  let src : WordSource μ (input g rows freshBoth).measure rows :=
    ⟨_, (coords h).1, (coords h).2⟩
  exact energy_bound t g a b s rows y e freshBoth he ok hk has src m
    (hi.comp measurable_id (measurable_of_countable (tape g freshBoth)))

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
