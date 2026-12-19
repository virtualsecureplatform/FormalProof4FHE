module

public import FormalProof4FHE.TFHE.PBSDigitEnergy
public import FormalProof4FHE.TFHE.PBSExactWeights
public import FormalProof4FHE.TFHE.PBSGateCipher

@[expose] public section

/-! Joint correctness and output radius for two stock gate calls.
The projection and digit energy exceptions are bounded at fixed error
words. The compensated row tail is bounded at fixed masks. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates
open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators
noncomputable section

variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock) {l : Limits}

theorem energy_check : tight.checkEnergy g = true := by cases g <;> decide +kernel

variable {both : Bool}

theorem restricted {q : ℚ} {d : ℕ} {bit : Bool} {u : ℕ}
    (center : ℤ) (lut : LUT) (hu : Bounded s (backend t s) u)
    (hp : valid (params stock g) = true)
    (ha : fits 43 (lowRadius (params stock g)) (addressProxy (params stock g)) = true)
    (ho : fits 43 (outputBudget stock u q (1/d)) (proxyFor both) = true)
    (hw : Window lut center bit) (hm : maskPass s = true) :
    (samplingLaw stock (g.distribution stock rows.br) rows).real
      {x | ¬ Within (extracted s.highKey (s.acc (backend t s) center (words x) lut stock.n)).val
          (encodeWord bit) (1/(d:ℝ)) ∧
        |projectionSum stock s (backend t s) center lut (words x) hu| < (q:ℝ) ∧
          ¬ Energy.over s t center lut both (words x)} ≤ 1/2^43 := by
  let p := stock
  let f := backend t s
  let v := incoming p g rows
  let run := (setup p g s).run (engine p g f) center lut v hp
    (engine_ok p g s f hu) (rowLaws p g rows)
  have hm' : ∀ x, maskOK (params p g) (List.ofFn (run.noise.addr x).mask) = true := by
    intro x
    change maskOK _ (List.ofFn ((setup p g s).address center (words x)).mask) = true
    rw [fixed_mask]
    exact (mask_eq p g s).trans hm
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
      rw [law_eq p g rows]
      exact Energy.controlled s t center lut _ rows ho
  have hb := rows_restricted (allowance := q) (radius := 1/d) ha
    (fun x : Tape (params p g) => ¬ Energy.over s t center lut both (words (p := stock) x))
    run.noise hm' hc
  rw [← law_eq p g rows]
  refine (measureReal_mono ?_).trans hb
  rintro x ⟨hbad,hq,hgood⟩
  refine ⟨?_,?_,hgood⟩
  · by_contra! h
    -- The center is exact, since both input errors are part of the law.
    have he : Within ((run.toLookup hp).word x).val (encodeWord bit) (1/(d:ℝ)) := by
      have hc := Lookup.close (model := run.noise) (center := center) (e := 0) (d := d)
        (bit := bit) (lut := lut)
      rw [add_zero center] at hc
      simp only [add_zero, Int.cast_zero, zero_div] at hc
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

def limitedEvent (both : Bool) (l : Limits) (x : Errors stock) :=
  FitsKey l s ∧ maskPass s = true ∧ failure t g a b s x (1/(l.d:ℝ)) ∧
    |projected t g a b s x| < (l.rounding:ℝ) ∧ ¬ Energy.over s t (g.center a b) positive both x

theorem limited_tail (ok : l.checkMode both g = true) :
    (samplingLaw stock (g.distribution stock rows.br) rows).real
      {x | limitedEvent t g a b s both l (words x)} ≤ 1/2^43 := by
  by_cases hk : FitsKey l s
  · by_cases hm : maskPass s = true
    · simp only [Limits.checkMode, Bool.and_eq_true, decide_eq_true_eq] at ok
      refine (measureReal_mono ?_).trans
        (restricted t g s rows (g.center a b) positive (hk.bounded t)
          ok.1.1.2 ok.1.2 ok.2 (g.window a b) hm)
      rintro x ⟨_,_,bad,small⟩
      exact ⟨(failure_iff t g a b s _ ok.1.1.1).mp bad, small⟩
    · simp [limitedEvent, hm]
  · simp [limitedEvent, hk]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem energy_tail (has : both = true → ActiveKey s)
    (src : WordSource μ (g.distribution stock rows.br) rows)
    (m : MaskSource μ) (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | Energy.over (drawSetup g s y (m.draw ω)) t (g.center a b) positive both
      (values (src.draw ω))} ≤ 1/2^44 := by
  let event (u : Setup stock) (x : WordTape stock) :=
    Energy.over u t (g.center a b) positive both (values x)
  refine uniform_bound m.joint src.joint.aemeasurable hi
    (fun v x => event (drawSetup g s y v) x) (by norm_num) ?_
  intro x
  rw [mean g s y (fun u => flag (event u x))]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  let p := Trial.mk t (combined g s y v) (g.center a b) (values x) positive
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

theorem energy_bound (ok : l.checkMode both g = true) (hk : FitsKey l s)
    (has : both = true → ActiveKey s)
    (src : WordSource μ (g.distribution stock rows.br) rows) (m : MaskSource μ)
    (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | failure t g a b (drawSetup g s y (m.draw ω)) (values (src.draw ω))
      (1/(l.d:ℝ))} ≤ 7/2^44 := by
  have hr := src.randomSetup (bits := 43) m.draw m.joint.aemeasurable hi (drawSetup g s y)
    (fun u => limitedEvent t g a b u both l) (fun u => limited_tail t g a b u rows ok)
  have hm := mask_tail g s y m
  have hd := energy_tail t g a b s rows y has src m hi
  have hp := rotation_tail t g a b s rows y hk src m hi
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hm ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add hd hr)) hp))).trans (by norm_num)))
  intro ω bad
  let u := drawSetup g s y (m.draw ω)
  by_cases h : maskPass u = true
  · right
    rcases lt_or_ge |projected t g a b u (values (src.draw ω))| (l.rounding:ℝ) with he|he
    · exact Or.inl (or_iff_not_imp_left.mpr fun hn => ⟨⟨hk.low,hk.high⟩, h, bad, he, hn⟩)
    · exact Or.inr he
  · exact Or.inl h

attribute [local instance] word_prob'

theorem mode_source (ok : l.checkMode both g = true) (hk : FitsKey l s)
    (has : both = true → ActiveKey s)
    {d : Ω → Samples} (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | failure t g a b (drawSetup g s y (m.draw ω))
      (values (assemble g (d ω))) (1/(l.d:ℝ))} ≤ 7/2^44 := by
  have h := sample_law g rows hd
  let src : WordSource μ (g.distribution stock rows.br) rows :=
    ⟨_, (coords h).1, (coords h).2⟩
  exact energy_bound t g a b s rows y ok hk has src m
    (hi.comp measurable_id (measurable_of_countable (assemble g)))

theorem energy_source (ok : l.checkEnergy g = true) (hk : FitsKey l s)
    {d : Ω → Samples} (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | failure t g a b (drawSetup g s y (m.draw ω))
      (values (assemble g (d ω))) (1/(l.d:ℝ))} ≤ 7/2^44 :=
  mode_source t g a b s rows y (both := false) ok hk (by simp) hd m hi

theorem inactive (h : ¬ActiveKey s) : highWeight s = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hh : |s.highKey i| ≠ 1 := fun e => h ⟨i,e⟩
  have hl := abs_le.mp (s.highSmall i)
  have : s.highKey i = 0 := by
    by_contra hn
    apply hh
    rcases le_total 0 (s.highKey i) with hu|hu
    · rw [abs_of_nonneg hu]; omega
    · rw [abs_of_nonpos hu]; omega
  simp [this]

/-- For an arbitrary weight ceiling, the zero key uses the mask-only proof. -/
theorem all_source (ok : l.checkAll g = true) (hk : FitsKey l s)
    {d : Ω → Samples} (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | failure t g a b (drawSetup g s y (m.draw ω))
      (values (assemble g (d ω))) (1/(l.d:ℝ))} ≤ 7/2^44 := by
  obtain ⟨h₁,h₀⟩ := Bool.and_eq_true _ _ |>.mp ok
  by_cases h : ActiveKey s
  · exact mode_source t g a b s rows y h₁ hk (fun _ => h) hd m hi
  have he := inactive s h
  have hl : lowWeight s.key ≤ 0 := by have := high_split s; omega
  exact energy_source t g a b s rows y h₀ ⟨hl,he.le⟩ hd m hi

theorem fixed_energy_check : tightFixed.checkEnergy g = true := by cases g <;> decide +kernel

theorem fixedEnergy40 {d : Ω → Samples} (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | failure t g a b (drawSetup g s y (m.draw ω))
      (values (assemble g (d ω))) (1/27)} ≤ 1/2^40 := by
  have hk : FitsKey tightFixed s := ⟨(all_keys s).low, (all_keys s).high⟩
  have h := energy_source t g a b s rows y (fixed_energy_check g) hk hd m hi
  simpa only [tightFixed, Nat.cast_ofNat] using h.trans (show (7:ℝ)/2^44 ≤ 1/2^40 by norm_num)

theorem energy_product (hk : FitsKey tight s) :
    (experiment rows).real {v | failure t g a b (drawSetup g s y v.1)
      (values (assemble g v.2)) (1/(tight.d:ℝ))} ≤ 7/2^44 :=
  energy_source t g a b s rows y (energy_check g) hk measurePreserving_snd.hasLaw
    (masks rows) (independent rows)

private theorem sampled_tail (key : (uniform Base).real {v | ¬ FitsKey l (baseSetup v)} ≤ 1/2^44)
    (run : ∀ (z : Setup stock) (w : Gate.Mask stock), FitsKey l z →
      (experiment rows).real {v | failure t g a b (drawSetup g z w v.1)
        (values (assemble g v.2)) (1/(l.d:ℝ))} ≤ 7/2^44) :
    (stockExperiment rows).real {v | stockFailure t g a b v (1/(l.d:ℝ))} ≤ 1/2^41 := by
  have hk : (stockExperiment rows).real
      {v | ¬ FitsKey l (baseSetup v.1)} ≤ 1/2^44 := by
    have hf : HasLaw Prod.fst (uniform Base) (stockExperiment rows) := measurePreserving_fst.hasLaw
    rw [hf.measureReal_eq (p := fun u => ¬ FitsKey l (baseSetup u))
      ((Set.to_countable _).measurableSet)]
    exact key
  have hb : (stockExperiment rows).real {v | FitsKey l (baseSetup v.1) ∧
      stockFailure t g a b v (1/(l.d:ℝ))} ≤ 7/2^44 := by
    apply average
    · norm_num
    intro u
    by_cases h : FitsKey l (baseSetup u)
    · simp only [h, true_and]
      apply average
      · norm_num
      intro r
      exact run (baseSetup u) (rightMask r) h
    · norm_num [h]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hk hb).trans (by norm_num)))
  intro v bad
  exact or_iff_not_imp_left.mpr fun h => ⟨not_not.mp h, bad⟩

theorem tight41 :
    (stockExperiment rows).real {v | stockFailure t g a b v (1/40)} ≤ 1/2^41 := by
  simpa only [tight, Nat.cast_ofNat] using
    sampled_tail t g a b rows Exact.key_tail (fun z w => energy_product t g a b z rows w)

def outside (w : Word) (bit : Bool) : Prop :=
  decodeWord w ≠ bit ∨ ¬ Within w.val (encodeWord bit) (1/40) ∨ 107374182 < distance w bit

theorem outside_iff (w : Word) (bit : Bool) :
    outside w bit ↔ ¬ Within w.val (encodeWord bit) (1/40) := by
  have hd := within_iff w bit (show 8 < 40 by decide)
  norm_num at hd
  unfold outside
  refine ⟨fun h hn => ?_, fun hn => Or.inr (Or.inl hn)⟩
  rcases h with h|h|h
  · exact h (hn.decode (by norm_num))
  · exact h hn
  · exact (not_lt_of_ge (hd.mp (by simpa using hn))) h

/-- Both level-1 inputs are sampled before `Native.combine`. Includes
the bit decision, a strict radius in turns and the corresponding
inclusive integer distance, all under the same probability budget. -/
theorem tightOutput41 :
    (Gates.stockExperiment rows).real {d |
      outside (outputPhase t g a b d) (g.truth a b)} ≤ 1/2^41 := by
  refine (measureReal_mono ?_).trans (tight41 t g a b rows)
  intro d bad
  rw [Set.mem_ofPred, outside_iff, output_eq] at bad
  exact Or.inr bad

/-- Both gates share both ciphertexts, and the same sampled evaluation key. -/
theorem tightNandXor40 :
    (stockExperiment rows).real {v |
      outside (outputPhase t .nand a b v) (!(a && b)) ∨
      outside (outputPhase t .xorGate a b v) (a != b)} ≤ 1/2^40 :=
  (measureReal_union_le _ _).trans ((add_le_add
    (tightOutput41 t .nand a b rows) (tightOutput41 t .xorGate a b rows)).trans (by norm_num))

theorem joint_check : joint.checkAll g = true := by cases g <;> decide +kernel
theorem universal_check : universal.checkAll g = true := by cases g <;> decide +kernel

theorem universal40 {d : Ω → Samples} (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | failure t g a b (drawSetup g s y (m.draw ω))
      (values (assemble g (d ω))) (1/29)} ≤ 1/2^40 := by
  have hk : FitsKey universal s := ⟨(all_keys s).low, (all_keys s).high⟩
  have h := all_source t g a b s rows y (universal_check g) hk hd m hi
  simpa only [universal, Nat.cast_ofNat] using h.trans (show (7:ℝ)/2^44 ≤ 1/2^40 by norm_num)

def outsideAt (l : Limits) (w : Word) (bit : Bool) : Prop :=
  decodeWord w ≠ bit ∨ ¬ Within w.val (encodeWord bit) (1/(l.d:ℝ)) ∨ l.maxDistance < distance w bit

theorem outsideAt_iff (w : Word) (bit : Bool) (hd : 8 < l.d) :
    outsideAt l w bit ↔ ¬ Within w.val (encodeWord bit) (1/(l.d:ℝ)) := by
  refine ⟨fun h hn => ?_, fun hn => Or.inr (Or.inl hn)⟩
  rcases h with h|h|h
  · exact h (hn.decode (by exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd.le)))
  · exact h hn
  · exact (not_lt_of_ge ((within_iff w bit hd).mp hn)) h

def outside44 (w : Word) (bit : Bool) : Prop :=
  decodeWord w ≠ bit ∨ ¬ Within w.val (encodeWord bit) (1/44) ∨ 97612893 < distance w bit

theorem jointOutput41 :
    (stockExperiment rows).real {v |
      outside44 (outputPhase t g a b v) (g.truth a b)} ≤ 1/2^41 := by
  have hk : (uniform Base).real {v | ¬ FitsKey joint (baseSetup v)} ≤ 1/2^44 := by
    have he (z : Setup stock) : FitsKey joint z ↔ FitsKey tight z :=
      ⟨fun h => ⟨h.low,h.high⟩, fun h => ⟨h.low,h.high⟩⟩
    simp only [he]
    exact Exact.key_tail
  refine (measureReal_mono ?_).trans (sampled_tail t g a b rows hk (fun z w hz =>
    all_source t g a b z rows w (joint_check g) hz measurePreserving_snd.hasLaw
      (masks rows) (independent rows)))
  intro v bad
  apply Or.inr
  rw [← output_eq]
  apply (outsideAt_iff _ _ (l := joint) (by decide)).mp
  simpa only [outsideAt, joint, Nat.cast_ofNat, Limits.maxDistance, Set.mem_ofPred_eq,
    outside44, show ((2:ℕ)^32-1)/44 = 97612893 by decide] using bad

/-- The same sampled secret, both inputs, switching table and bootstrapping key. -/
theorem jointNandXor40 :
    (stockExperiment rows).real {v |
      outside44 (outputPhase t .nand a b v) (!(a && b)) ∨
      outside44 (outputPhase t .xorGate a b v) (a != b)} ≤ 1/2^40 :=
  (measureReal_union_le _ _).trans ((add_le_add
    (jointOutput41 t .nand a b rows) (jointOutput41 t .xorGate a b rows)).trans (by norm_num))

/-- Actual extracted phase with the fixed secret and the fresh masks and errors. -/
def fixedPhase (m : Masks) (v : Samples) : Word :=
  (BitVec.ofInt 32 (Native.phase s (run t g a b s y m v))).toFin

theorem fixedPhase_eq (m : Masks) (v : Samples) :
    fixedPhase t g a b s y m v = phase t g a b (drawSetup g s y m) (values (assemble g v)) := by
  rw [fixedPhase, run_eq]
  let acc := Native.accumulator (t.library stock) (drawSetup g s y m) (g.center a b)
    (values (assemble g v)) positive
  have he := Native.extract_phase s acc
  apply Fin.ext
  change (BitVec.ofInt 32 (Native.phase s (Native.extractCipher acc))).toNat = (extracted s.highKey acc).val
  apply Int.ofNat_injective
  exact (Native.unsigned 32 _).trans (Eq.trans he
    (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (extracted s.highKey acc).isLt)))

theorem keyOutput (ok : l.checkKey g = true)
    (lo : lowWeight s.key = l.low) (high : highWeight s = l.high)
    {d : Ω → Samples} (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | outsideAt l (fixedPhase t g a b s y (m.draw ω) (d ω)) (g.truth a b)} ≤ 7/2^44 := by
  have hc := (Bool.and_eq_true _ _ |>.mp ok).2
  have hp : (l.high != 0) = true → ActiveKey s := by
    intro hn
    by_contra h
    rw [← high, inactive s h] at hn
    exact (by decide : ((0:ℕ) != 0) ≠ true) hn
  refine (measureReal_mono ?_).trans
    (mode_source t g a b s rows y hc ⟨lo.le,high.le⟩ hp hd m hi)
  intro ω bad
  simp only [Limits.checkMode, Bool.and_eq_true, decide_eq_true_eq] at hc
  apply Or.inr
  rw [← fixedPhase_eq]
  exact (outsideAt_iff _ _ hc.1.1.1).mp bad

/-- Weight equality connects the executable arithmetic check to the actual secret.
There is no averaging over secrets here. -/
theorem keyPair40 (ok : l.checkPair = true)
    (lo : lowWeight s.key = l.low) (high : highWeight s = l.high)
    {d : Ω → Samples} (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | outsideAt l (fixedPhase t .nand a b s y (m.draw ω) (d ω)) (!(a && b)) ∨
      outsideAt l (fixedPhase t .xorGate a b s y (m.draw ω) (d ω)) (a != b)} ≤ 1/2^40 := by
  obtain ⟨hn,hx⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact (measureReal_union_le _ _).trans ((add_le_add
    (keyOutput t .nand a b s rows y hn lo high hd m hi)
    (keyOutput t .xorGate a b s rows y hx lo high hd m hi)).trans (by norm_num))

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates
