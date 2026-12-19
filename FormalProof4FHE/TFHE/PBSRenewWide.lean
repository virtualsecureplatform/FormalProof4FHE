module
public import FormalProof4FHE.TFHE.PBSRenewCipher
/-! Per-offset certificate for shared-key feedback. The row and projection
tests each use 51 bits, leaving room to take the union over 189 offsets.
We allow 98/2048 turn at the input and certify a strict 1/42 turn output. -/
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators
noncomputable section
def Gates.Limits.wide (l : Gates.Limits) : Rat :=
  (((l.low:Rat) * l.high * (444/1000000) + 38) / 16384) + (l.low:Rat) * 8192 / 2^32
namespace Trial
variable (p : Trial) (w : RoundIdx → Poly)
theorem wide_one (hw : ∀ i j, |w i j| ≤ 1) {b : ℝ} (hb : (∑ i, exponent (w i)) + 38 ≤ b) :
    (𝔼 R, flag (b ≤ p.actual w R)) ≤ 1/2^53 := by
  have ht : (𝔼 R, flag (p.clean R stock.n ∧ b ≤ p.actual w R)) ≤ 1/2^54 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos b)
    rw [Finset.mul_expect]
    refine le_trans ?_ ((p.total_mgf w hw).trans ?_)
    · apply Finset.expect_le_expect
      intro R _
      by_cases h : p.clean R stock.n ∧ b ≤ p.actual w R
      · rw [flag_true h, flag_true h.1, one_mul, mul_one]
        exact Real.exp_le_exp.mpr h.2
      · rw [flag_false h, mul_zero]
        exact mul_nonneg (flag_nonneg _) (Real.exp_pos _).le
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    have hh : (∑ i, exponent (w i)) + 1/2 + (54:ℕ) * Real.log 2 ≤ b := by
      push_cast
      linarith [Real.log_two_lt_d9]
    simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      using Real.exp_le_exp.mpr hh
  refine le_trans (b := 𝔼 R, (flag (p.clean R stock.n ∧ b ≤ p.actual w R) +
    flag (∃ j, p.omitted j (p.state R j.val)))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    apply flag_union
    intro h
    exact or_iff_not_imp_right.mpr fun hn => ⟨fun j _ hj => hn ⟨j,hj⟩, h⟩
  rw [Finset.expect_add_distrib]
  exact (add_le_add ht p.any_omitted).trans (by norm_num)

theorem wide_two (hw : ∀ i j, |w i j| ≤ 1) {b : ℝ} (hb : (∑ i, exponent (w i)) + 38 ≤ b) :
    (𝔼 R, flag (b ≤ |p.actual w R|)) ≤ 1/2^52 := by
  have hn (i j) : |(-w) i j| ≤ 1 := by simpa using hw i j
  have hb' : (∑ i, exponent ((-w) i)) + 38 ≤ b := by simpa [exponent] using hb
  have he (R : RingTape) : p.actual (-w) R = -p.actual w R := by
    simp only [actual, valueAt, Pi.neg_apply, score, Int.cast_neg, neg_mul, neg_div,
      Finset.sum_neg_distrib]
  refine le_trans (b := 𝔼 R, (flag (b ≤ p.actual w R) +
    flag (b ≤ p.actual (-w) R))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    rw [he]
    exact flag_union (by rw [abs_eq_max_neg, le_max_iff]; exact id)
  rw [Finset.expect_add_distrib]
  exact (add_le_add (p.wide_one w hw hb) (p.wide_one _ hn hb')).trans (by norm_num)

theorem wide_projection {l : Gates.Limits} (h : FitsKey l p.s) :
    (𝔼 R, flag ((l.wide:ℝ) ≤ |∑ i, ∑ j, (p.trace R).term (i,j)|)) ≤ 1/2^52 := by
  let b : ℝ := (l.low:ℝ) * l.high * (444/1000000) + 38
  have hb : (∑ i, exponent (p.weights i)) + 38 ≤ b := by
    rw [exponent_sum]
    unfold b
    gcongr
    · exact h.low
    · exact h.high
  refine le_trans ?_ (p.wide_two _ p.weights_le hb)
  apply Finset.expect_le_expect
  intro R _
  rw [sum_all]
  by_cases hn : b ≤ |p.actual p.weights R|
  · rw [flag_true hn]
    unfold flag
    split <;> norm_num
  have ht := abs_add_le (∑ i, (p.trace R).term (i,0)) (p.actual p.weights R / 16384)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16384)] at ht
  rw [flag_false hn]
  refine (flag_false ?_).le
  unfold Gates.Limits.wide
  push_cast
  unfold b at hn
  have hl : (lowWeight p.s.key:ℝ) ≤ l.low := by exact_mod_cast h.low
  linarith only [ht, hn, p.body_bound R, hl]

end Trial
namespace Energy
open Gates
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)
theorem signedWide (a : ℝ) :
    (samplingLaw stock ν laws).real
      {x | 53*Real.log 2 ≤ score (weight s t c lut) noise stock.bkSD a (brTerms stock) x}
      ≤ 1/2^53 := by
  refine tail 53 (weight_meas s t c lut) noise_meas ?_ a (fresh s t c lut ν laws a)
  intro j hj
  have h := drawLaw (ν := ν) laws (ringSlot j ())
  rw [ringSlot, dite_eq_left hj] at h
  unfold noise
  rw [ringSlot, dite_eq_left hj]
  exact laws.br.draw h

theorem reserveWide {both : Bool} {q : ℚ} (ok : fits 51 q (proxyFor both) = true) :
    ∃ a : ℝ, 0 < a ∧
      53 * Real.log 2 ≤ a*(1/8-(q:ℝ)) - (stock.bkSD:ℝ)^2 * a^2 * (cap both) / 2 := by
  obtain ⟨_,hr,hp,hq⟩ := of_decide_eq_true ok
  have hpos : (0:ℝ) < (proxyFor both) := by exact_mod_cast hp
  have hrad : (q:ℝ) < 1/8 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hr
  have h := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at h
  have hl : Real.log 2 ≤ (logTwoUpper:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
  have hh : 2*((proxyFor both):ℝ)*(53*Real.log 2) ≤ (1/8-(q:ℝ))^2 :=
    le_trans (by gcongr; norm_num) h
  have he : ((proxyFor both):ℝ) = (cap both) * (stock.bkSD:ℝ)^2 := by
    unfold proxyFor; push_cast; rfl
  refine ⟨(1/8-(q:ℝ))/(proxyFor both), div_pos (by linarith) hpos, ?_⟩
  rw [show (stock.bkSD:ℝ)^2 * ((1/8-(q:ℝ))/(proxyFor both))^2 * (cap both) =
    ((proxyFor both):ℝ)*((1/8-(q:ℝ))/(proxyFor both))^2 by rw [he]; ring]
  field_simp
  linarith

theorem controlledWide {both : Bool} {q : ℚ} (ok : fits 51 q (proxyFor both) = true) :
    (samplingLaw stock ν laws).real {x |
      1/8-(q:ℝ) ≤ |sum (weight s t c lut) noise (brTerms stock) x| ∧
        ¬ over s t c lut both (words x)} ≤ 1/2^53 + 1/2^53 := by
  obtain ⟨a,ha,hr⟩ := reserveWide ok
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (signedWide s t c lut ν laws a) (signedWide s t c lut ν laws (-a))))
  rintro x ⟨hs,hg⟩
  have he := capped s t c lut both x hg
  have hp := mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ) ≤ (stock.bkSD:ℝ)^2*a^2)
  rcases le_abs.mp hs with h|h
  · left
    exact hr.trans (sub_le_sub (mul_le_mul_of_nonneg_left h ha.le) (by linarith only [hp]))
  · right
    simp only [Set.mem_ofPred_eq, score, neg_sq, neg_mul]
    linarith only [hr,hp,mul_le_mul_of_nonneg_left h ha.le]
end Energy
namespace Gates.Renew.Wide
open scoped Fin.CommRing
private theorem small {x : ℝ} (h : |x| ≤ 1/2) :
    Real.exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4/18 := by
  have ht := (abs_le.mp (Real.exp_bound (h.trans (by norm_num))
    (show (0:ℕ) < 4 by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  rw [show |x|^4 = x^4 by exact Even.pow_abs (by decide : Even 4) x] at ht
  linarith [sq_nonneg (x^2)]

def major (b : Bool) (j : Fin 32) : ℤ := 18874368 + 589824*z b j + 9216*(z b j)^2 + 96*(z b j)^3 + (z b j)^4

theorem mgf (b : Bool) : (𝔼 j, Real.exp (cost b j)) ≤ Real.exp (59/1000) := by
  have hm (j : Fin 32) : Real.exp (cost b j) ≤ (major b j:ℝ)/18874368 := by
    have h : |z b j| ≤ 16 := by
      unfold z
      split <;> norm_num [roundingError, halfStep, abs_le] <;> omega
    have hr : |(z b j:ℝ)| ≤ 16 := by exact_mod_cast h
    refine (small (x := cost b j) (by rw [cost,abs_div]; norm_num; linarith)).trans ?_
    unfold cost major
    push_cast
    exact le_of_eq (by ring)
  have h : (∑ j, major b j) ≤ 639447312 := by
    rw [← List.sum_ofFn]
    cases b <;> decide +kernel
  have hr : ((∑ j, major b j : ℤ):ℝ) ≤ 639447312 := by exact_mod_cast h
  refine (Finset.expect_le_expect (fun j _ => hm j)).trans ?_
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, ← Int.cast_sum, Fintype.card_fin]
  refine le_trans ?_ (Real.add_one_le_exp _)
  norm_num only [Nat.cast_ofNat]
  linarith

theorem side (k : RoundIdx → Bool) :
    (𝔼 v, flag (75 ≤ signedSum k v)) ≤ 1/2^54 := by
  refine exp_tail (signedSum k) (b := 75)
    (exp_product (fun i => cost (k i)) (fun i => mgf _)) (fun _ h => h) ?_
  rw [Fintype.card_fin, show stock.n = 630 by rfl]
  push_cast
  linarith [Real.log_two_lt_d9]

def pass (s : Setup stock) := |signedSum s.key (lowField s)| < 75

theorem terms (s : Setup stock) (h : pass s) :
    |∑ i, (s.address 0 0).term i| ≤ 1200/65536 := by
  have he : signedSum s.key (lowField s) = (∑ i, (s.address 0 0).term i)*4096 := by
    rw [signedSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [cost, z, field_eq, AddressData.term, show stock.lowBits = 16 by rfl,
      show (s.address 0 0).key = s.key by rfl]
    cases s.key i <;> norm_num <;> ring
  unfold pass at h
  rw [he, abs_mul] at h
  norm_num at h
  linarith

variable (g : Gate) (s : Setup stock) (y : Gate.Mask stock)
theorem signed_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (m : MaskSource μ) :
    μ.real {ω | ¬ pass (drawSetup g s y (m.draw ω))} ≤ 1/2^53 := by
  rw [m.joint.measureReal_eq (p := fun a => ¬ pass (drawSetup g s y a))
    ((Set.to_countable _).measurableSet), uniform_mean, mean g s y (fun u => flag (¬pass u))]
  have hr (a : Prefix) (R : RingTape) :
      pass (withRing (combined g s y a) R) = pass (combined g s y a) := rfl
  simp only [hr, Fintype.expect_const]
  change (𝔼 a, flag (¬ |signedSum s.key (lowField (combined g s y a))| < 75)) ≤ _
  rw [low_uniform g s y (fun v => flag (¬ |signedSum s.key v| < 75))] -- key unchanged
  refine le_trans (b := 𝔼 v, (flag (75 ≤ signedSum s.key v) +
    flag (75 ≤ signedSum (fun i => !(s.key i)) v))) ?_ ?_
  · apply Finset.expect_le_expect
    intro v _
    have hn : signedSum (fun i => !(s.key i)) v = -signedSum s.key v := by
      rw [signedSum, signedSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases s.key i <;> simp [cost,z] <;> ring
    rw [hn]
    by_cases h : ¬ |signedSum s.key v| < 75
    · rw [flag_true h]
      rcases le_abs.mp (le_of_not_gt h) with h|h
      · exact (flag_true h).symm.le.trans (le_add_of_nonneg_right (flag_nonneg _))
      · exact (flag_true h).symm.le.trans (le_add_of_nonneg_left (flag_nonneg _))
    · rw [flag_false h]
      exact add_nonneg (flag_nonneg _) (flag_nonneg _)
  · rw [Finset.expect_add_distrib]
    exact (add_le_add (side _) (side _)).trans (by norm_num)

def budget (p : Params) : ℚ := switchRadius p +
  (((halfStep (p.lowBits - 11) : ℚ) + 1/2) / 2^p.lowBits + 1200/65536) + 98/2048

def check (l : Limits) (both : Bool) (g : Gate) : Bool :=
  decide (8 < l.d) && valid (params stock g) &&
    fits 51 (budget (params stock g)) (addressProxy (params stock g)) &&
    fits 51 (outputBudget stock l.units l.wide (1/l.d)) (proxyFor both)
def lim : Limits := ⟨409,694,42⟩
theorem ok (g : Gate) : check lim true g && check lim.zeroCase false g := by
  cases g <;> decide +kernel
variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock) {l : Limits}

section
variable {p : Params} {u : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω]

theorem shifted_rows (e : ℤ) (he : |(e:ℝ)/2^32| ≤ 98/2048) {bits : ℕ} {allowance radius : ℚ} (haOK : fits bits (budget p) (addressProxy p) = true)
    (good : Ω → Prop)
    (m : NoiseModel p u μ)
    (mask : ∀ ω, |∑ i, (m.addr ω).term i| ≤ 1200/65536)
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
theorem restricted (he₀ : |(e:ℝ)/2^32| ≤ 98/2048) {q : ℚ} {d : ℕ} {bit : Bool} {u : ℕ}
    (center : ℤ) (lut : LUT) (hu : Bounded s (backend t s) u)
    (hp : valid (params stock g) = true)
    (ha : fits 51 (budget (params stock g)) (addressProxy (params stock g)) = true)
    (ho : fits 51 (outputBudget stock u q (1/d)) (proxyFor both) = true)
    (hw : Window lut (center-e) bit) (hm : pass s) :
    (samplingLaw stock (input g rows freshBoth).measure rows).real
      {x | ¬ Within (extracted s.highKey (s.acc (backend t s) center (words x) lut stock.n)).val
          (encodeWord bit) (1/(d:ℝ)) ∧
        |projectionSum stock s (backend t s) center lut (words x) hu| < (q:ℝ) ∧
          ¬ Energy.over s t center lut both (words x)} ≤ 1/2^51 := by
  let p := stock
  let f := backend t s
  let v := input g rows freshBoth
  let run := (setup p g s).run (engine p g f) center lut v hp
    (engine_ok p g s f hu) (rowLaws p g rows)
  have hm' : ∀ x, |∑ i, (run.noise.addr x).term i| ≤ 1200/65536 := by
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
        ¬ Energy.over s t center lut both (words (p := stock) x)} ≤ 1/2^53 + 1/2^53 := by
    refine (measureReal_mono ?_).trans (show
      (samplingLaw (params p g) v.measure (rowLaws p g rows)).real {x |
        1/8 - (outputBudget stock u q (1/d) : ℝ) ≤
          |Energy.sum (Energy.weight s t center lut) Energy.noise (brTerms stock) x| ∧
          ¬ Energy.over s t center lut both (words (p := stock) x)} ≤ 1/2^53 + 1/2^53 from ?_)
    · rintro x ⟨hx,hy⟩
      refine ⟨?_,hy⟩
      rw [← he x]
      exact hx
    · unfold v
      rw [in_eq g rows freshBoth]
      exact Energy.controlledWide s t center lut _ rows ho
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
    |proj t g a b s e x| < (l.wide:ℝ) ∧ ¬ Energy.over s t (g.center a b + e) positive both x

theorem limited_tail (he : |(e:ℝ)/2^32| ≤ 98/2048) (ok : check l both g = true) :
    (samplingLaw stock (input g rows freshBoth).measure rows).real
      {x | limitedEvent t g a b s e both l (words x)} ≤ 1/2^51 := by
  by_cases hk : FitsKey l s
  · by_cases hm : pass s
    · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
      refine (measureReal_mono ?_).trans
        (restricted (bit := g.truth a b) t g s rows e freshBoth he (g.center a b + e) positive (hk.bounded t)
          ok.1.1.2 ok.1.2 ok.2 (by rw [add_sub_cancel_right]; exact g.window a b) hm)
      rintro x ⟨_,_,bad,small⟩
      exact ⟨bad, small⟩
    · simp [limitedEvent, hm]
  · simp [limitedEvent, hk]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem rotation_tail (hk : FitsKey l s) (src : WordSource μ (input g rows freshBoth).measure rows)
    (m : MaskSource μ) (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | (l.wide:ℝ) ≤ |proj t g a b (drawSetup g s y (m.draw ω)) e
      (values (src.draw ω))|} ≤ 1/2^52 := by
  let event (u : Setup stock) (x : WordTape stock) :=
    (l.wide:ℝ) ≤ |proj t g a b u e (values x)|
  refine uniform_bound m.joint src.joint.aemeasurable hi
    (fun v x => event (drawSetup g s y v) x) (by norm_num) ?_
  intro x
  rw [mean g s y (fun u => flag (event u x))]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  let p := Trial.mk t (combined g s y v) (g.center a b + e) (values x) positive
  exact p.wide_projection (l := l) ⟨hk.low, hk.high⟩

theorem energy_tail (has : both = true → ActiveKey s)
    (src : WordSource μ (input g rows freshBoth).measure rows)
    (m : MaskSource μ) (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | Energy.over (drawSetup g s y (m.draw ω)) t (g.center a b + e) positive both
      (values (src.draw ω))} ≤ 1/2^54 := by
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
    simpa only [event, Energy.over, Bool.false_eq_true, false_and, or_false] using p.mask_energy45.trans (by norm_num : (1:ℝ)/2^55 ≤ 1/2^54)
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

theorem energy_bound (he : |(e:ℝ)/2^32| ≤ 98/2048) (ok : check l both g = true) (hk : FitsKey l s)
    (has : both = true → ActiveKey s)
    (src : WordSource μ (input g rows freshBoth).measure rows) (m : MaskSource μ)
    (hi : IndepFun m.draw src.draw μ) :
    μ.real {ω | bad t g a b (drawSetup g s y (m.draw ω)) e (values (src.draw ω))
      (1/(l.d:ℝ))} ≤ 15/2^54 := by
  have hr := src.randomSetup (bits := 51) m.draw m.joint.aemeasurable hi (drawSetup g s y)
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
    rcases lt_or_ge |proj t g a b u e (values (src.draw ω))| (l.wide:ℝ) with he|he
    · exact Or.inl (or_iff_not_imp_left.mpr fun hn => ⟨⟨hk.low,hk.high⟩, h, bad, he, hn⟩)
    · exact Or.inr he
  · exact Or.inl h


theorem mode_source (he : |(e:ℝ)/2^32| ≤ 98/2048) (ok : check l both g = true) (hk : FitsKey l s)
    (has : both = true → ActiveKey s)
    {d : Ω → Samples} (hd : HasLaw d (samples rows) μ) (m : MaskSource μ)
    (hi : IndepFun m.draw d μ) :
    μ.real {ω | bad t g a b (drawSetup g s y (m.draw ω)) e
      (values (tape g freshBoth (d ω))) (1/(l.d:ℝ))} ≤ 15/2^54 := by
  have (i : Slot stock) : IsProbabilityMeasure (wordLaw (input g rows freshBoth).measure rows i) := by
    have := (input g rows freshBoth).prob
    exact (Measure.isProbabilityMeasure_map_iff (toWord_measurable _).aemeasurable).mpr inferInstance
  have h := inputs g rows freshBoth hd
  let src : WordSource μ (input g rows freshBoth).measure rows :=
    ⟨_, (coords h).1, (coords h).2⟩
  exact energy_bound t g a b s rows y e freshBoth he ok hk has src m
    (hi.comp measurable_id (measurable_of_countable (tape g freshBoth)))

end Gates.Renew.Wide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
