module

public import FormalProof4FHE.TFHE.PBSBodyEnergy
public import FormalProof4FHE.TFHE.PBSPredictableEnergy

@[expose] public section

/-! Sum the squared signed digits actually used on the extraction path.
Use the mask-only fallback for the zero key and the two component
bounds whenever the high secret has a unit coefficient. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Energy
open MeasureTheory ProbabilityTheory Words Words.Fourier.Stockham Projected Gates
open scoped BigOperators
noncomputable section

theorem reindex (p : Params) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (brTerms p), f k) =
      ∑ i : Fin p.n, ∑ b, ∑ r, ∑ h, f (brIndex (p := p) i b r h) := by
  let e := (Equiv.prodCongr (Equiv.refl (Fin p.n)) (enumerate p)).trans finProdFinEquiv
  unfold brTerms
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Equiv.sum_comp e (fun i => f i.val)).symm.trans ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun h _ => ?_
  exact congrArg f (brNumber_val (p := p) i b r h)

variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)

def weight (i : ℕ) (x : Tape stock) : ℝ :=
  s.multiplier (backend t s) c lut (words x) i

def noise (i : ℕ) (x : Tape stock) := quantize 32 (x (ringSlot i ()))

theorem row_eq (x : Tape stock) (i : RoundIdx) (b : Bool) (r : Fin stock.levels) :
    (∑ h, (weight s t c lut (brIndex (p := stock) i b r h) x)^2) =
      row r (s.diff (backend t s) c (words x) lut i b) := by
  let j := (s.address c (words x)).target (i.val+1)
  apply Fintype.sum_equiv (order j)
  intro h
  rw [weight, Setup.multiplier_eq, rowWeight, Int.cast_mul, mul_pow]
  have hs (k : ℤ) : (sign k : ℝ)^2 = 1 := by
    rw [← sq_abs, show |(sign k:ℝ)| = 1 by exact_mod_cast abs_sign k, one_pow]
  rw [hs, mul_one]
  rfl

private theorem aggregate (p : Params) (f : ℕ → ℝ)
    (hm : ∀ i r, (∑ h, f (brIndex (p := p) i false r h)) ≤ 512000)
    (hb : ∀ i r h, f (brIndex (p := p) i true r h) ≤ 32^2) :
    (∑ k ∈ Finset.range (brTerms p), f k) ≤ (p.n:ℝ) * (p.levels*1024*32^2 + p.levels*512000) := by
  refine (reindex p f).le.trans ?_
  refine le_trans (b := ∑ _ : Fin p.n, ((p.levels:ℝ)*1024*32^2 + p.levels*512000)) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [Fintype.sum_bool]
    apply add_le_add
    · refine le_trans (b := ∑ _ : Fin p.levels, ∑ _ : Index, (32:ℝ)^2) ?_ ?_
      · exact Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun h _ => hb i r h
      simp [Index, mul_assoc]
    · refine le_trans (b := ∑ _ : Fin p.levels, (512000:ℝ)) ?_ ?_
      · exact Finset.sum_le_sum fun r _ => hm i r
      simp
  simp [mul_add]

theorem total (x : Tape stock) (he : ¬ energyBad s t c lut (words x)) :
    squares (weight s t c lut) (brTerms stock) x ≤ energyLimit := by
  refine (aggregate stock (fun k => (weight s t c lut k x)^2) ?_ ?_).trans (by norm_num [stock,tfhepp,energyLimit])
  · intro i r
    exact (row_eq s t c lut x i false r).le.trans (le_of_not_gt fun h => he ⟨i,r,h⟩)
  · intro i r h
    apply sq_le_sq.mpr
    rw [abs_of_pos (by norm_num : (0:ℝ)<32)]
    exact (s.multiplier_le (backend t s) c lut (words x) (brIndex (p := stock) i true r h)).trans
      (by norm_num [maxDigit, stock, tfhepp])

def over (both : Bool) (x : Errors stock) : Prop :=
  energyBad s t c lut x ∨ (both = true ∧ bodyBad s t c lut x)

theorem capped (both : Bool) (x : Tape stock) (he : ¬ over s t c lut both (words x)) :
    squares (weight s t c lut) (brTerms stock) x ≤ cap both := by
  cases both with
  | false => exact total s t c lut x (fun h => he (.inl h))
  | true =>
    rw [squares, reindex]
    refine le_trans (b := ∑ _ : RoundIdx, ∑ _ : Bool, ∑ _ : Fin stock.levels, (512000:ℝ)) ?_ ?_
    · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun r _ => ?_
      rw [row_eq]
      apply le_of_not_gt
      cases b
      · exact fun h => he (.inl ⟨i,r,h⟩)
      · exact fun h => he (.inr ⟨rfl,i,r,h⟩)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      norm_num [cap, bothLimit, stock, tfhepp]

theorem weight_meas (i : ℕ) : Measurable (weight s t c lut i) :=
  words_compute (fun x => (s.multiplier (backend t s) c lut x i : ℝ))

theorem noise_meas (i : ℕ) : Measurable (noise i) :=
  (quantize_measurable 32).comp (measurable_pi_apply _)

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)

theorem fresh (a : ℝ) (k : ℕ) (hk : k < brTerms stock) :
    IndepFun (fun x => (score (weight s t c lut) noise stock.bkSD a k x, a * weight s t c lut k x))
      (noise k) (samplingLaw stock ν laws) := by
  let d := weight s t c lut
  let obs := fun x => (score d noise stock.bkSD a k x, a * d k x)
  have hm : Measurable obs := (score_meas (weight_meas s t c lut) noise_meas a k).prodMk
    (measurable_const.mul (weight_meas s t c lut k))
  have hh : IndepFun obs (fun x => x (ringSlot k ())) (samplingLaw stock ν laws) := by
    apply independent_coord (coordinateLaw stock ν laws) _ hm
    intro x y h
    rw [ringSlot, dite_eq_left hk] at h
    have hw (i : ℕ) (hi : i ≤ k) : d i x = d i y :=
      congrArg Int.cast (s.predictable (backend t s) c lut h.words_eq i hi)
    have hs : sum d noise k x = sum d noise k y := by
      apply Finset.sum_congr rfl
      intro i hi
      have hj := Finset.mem_range.mp hi
      rw [hw i hj.le, noise, noise, h _ (by simp [ringSlot, hj.trans hk, Fin.ext_iff, hj.ne])]
    have hq : squares d k x = squares d k y :=
      Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (hw i (Finset.mem_range.mp hi).le)
    simp only [obs, score, hs, hq, hw k le_rfl]
  exact hh.comp measurable_id (quantize_measurable 32)

theorem signed (a : ℝ) :
    (samplingLaw stock ν laws).real
      {x | 45*Real.log 2 ≤ score (weight s t c lut) noise stock.bkSD a (brTerms stock) x}
      ≤ 1/2^45 := by
  refine tail 45 (weight_meas s t c lut) noise_meas ?_ a (fresh s t c lut ν laws a)
  intro j hj
  have h := drawLaw (ν := ν) laws (ringSlot j ())
  rw [ringSlot, dite_eq_left hj] at h
  unfold noise
  rw [ringSlot, dite_eq_left hj]
  exact laws.br.draw h

theorem reserve {both : Bool} {q : ℚ} (ok : fits 43 q (proxyFor both) = true) :
    ∃ a : ℝ, 0 < a ∧
      45 * Real.log 2 ≤ a*(1/8-(q:ℝ)) - (stock.bkSD:ℝ)^2 * a^2 * (cap both) / 2 := by
  obtain ⟨_,hr,hp,hq⟩ := of_decide_eq_true ok
  have hpos : (0:ℝ) < (proxyFor both) := by exact_mod_cast hp
  have hrad : (q:ℝ) < 1/8 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hr
  have h := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at h
  have hl : Real.log 2 ≤ (logTwoUpper:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
  have hh : 2*((proxyFor both):ℝ)*(45*Real.log 2) ≤ (1/8-(q:ℝ))^2 :=
    le_trans (by gcongr; norm_num) h
  have he : ((proxyFor both):ℝ) = (cap both) * (stock.bkSD:ℝ)^2 := by
    unfold proxyFor; push_cast; rfl
  refine ⟨(1/8-(q:ℝ))/(proxyFor both), div_pos (by linarith) hpos, ?_⟩
  rw [show (stock.bkSD:ℝ)^2 * ((1/8-(q:ℝ))/(proxyFor both))^2 * (cap both) =
    ((proxyFor both):ℝ)*((1/8-(q:ℝ))/(proxyFor both))^2 by rw [he]; ring]
  field_simp
  linarith

theorem controlled {both : Bool} {q : ℚ} (ok : fits 43 q (proxyFor both) = true) :
    (samplingLaw stock ν laws).real {x |
      1/8-(q:ℝ) ≤ |sum (weight s t c lut) noise (brTerms stock) x| ∧
        ¬ over s t c lut both (words x)} ≤ 1/2^45 + 1/2^45 := by
  obtain ⟨a,ha,hr⟩ := reserve ok
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (signed s t c lut ν laws a) (signed s t c lut ν laws (-a))))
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

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Energy
