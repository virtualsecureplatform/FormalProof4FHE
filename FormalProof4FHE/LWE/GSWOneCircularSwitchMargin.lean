import FormalProof4FHE.LWE.GSWOneCircularReorderLogWindow
import FormalProof4FHE.LWE.GSWOneCircularSwitchNear

/-! # A variable flooding allowance at the genuine triangular table -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin
open GSWSelfKey GSWSampling Prediction Extrapolate Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle TFHE.NoiseBounds

def exponent (k h : ℕ) := scale k ^ 2 - 3 * scale k - h
def allowance (k h : ℕ) := 2 ^ (scale k ^ 2 - scale k - h)

theorem size (k h : ℕ) (hk : 7 ≤ k) (hh : h ≤ scale k) :
    narrowPrecision k ≤ 2 ^ exponent k h :=
  (SingleScale.tolerance_bound k hk).trans (Nat.pow_le_pow_right (by decide)
    (by unfold exponent; omega))

theorem amplify (k h : ℕ) (hk : 7 ≤ k) (hh : h ≤ scale k) (j : Fin (scale k ^ 2)) :
    2 ^ (j.val - cutoff k) * (narrowPrecision k + 2^exponent k h) ≤ allowance k h := by
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add_right (size k h hk hh) _)).trans ?_
  rw [← two_mul,← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hs : 8 ≤ scale k := by unfold scale; omega
  have : 4 * scale k ≤ scale k ^ 2 := by nlinarith
  unfold cutoff exponent
  omega

theorem ratio (k h : ℕ) (hk : 7 ≤ k) (hh : h ≤ scale k) :
    allowance k h * 2 ^ h ≤ wideRadius k := by
  unfold allowance wideRadius GSWOneCircular.weight radius
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hs : 8 ≤ scale k := by unfold scale; omega
  have : 4 * scale k ≤ scale k ^ 2 := by nlinarith
  omega

noncomputable def expense (k h : ℕ) :=
  Reduction.loss (count k) (wideRadius k) (retries k)
    ((cubic k).choose 2 * (narrowPrecision k + GSWOneCircular.weight k) + allowance k h)

theorem price (k h : ℕ) (hk : 7 ≤ k) (hh : h ≤ scale k) :
    expense k h ≤ Core.floodCost cubic k + (count k:ℝ) * (1/2:ℝ)^h := by
  have hr : (allowance k h:ℝ) / (2 * wideRadius k + 1) ≤ (1/2:ℝ)^h := by
    rw [div_pow,one_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have ht : (allowance k h:ℝ) * 2 ^ h ≤ wideRadius k := by exact_mod_cast ratio k h hk hh
    linarith [Nat.cast_nonneg (α := ℝ) (wideRadius k)]
  unfold expense Core.floodCost Reduction.loss
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [Nat.cast_add,add_div]
  linarith [show 0 ≤ (GSWOneCircular.weight k:ℝ) / (2 * wideRadius k + 1) by positivity]

def Slack (h : ℕ → ℕ) : Prop :=
  (∀ᶠ k in Filter.atTop, h k ≤ scale k) ∧
  negligible (fun k ↦ ENNReal.ofReal ((1/2:ℝ)^(h k)))

theorem negligible_expense {h : ℕ → ℕ} (hh : Slack h) :
    negligible (fun k ↦ ENNReal.ofReal (expense k (h k))) := by
  have hn : negligible (fun k ↦ ENNReal.ofReal ((count k:ℝ) * (1/2:ℝ)^h k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hh.2 rowPolynomial)
    intro k
    rw [rowPolynomial_eval,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (Core.flood_negligible Block.fits) hn)
  filter_upwards [Filter.eventually_ge_atTop 7,hh.1] with k hk hs
  exact ENNReal.ofReal_le_ofReal (price k _ hk hs)

def Fits (k h : ℕ) (H : Signal k) (Y : Bits (cubic k) → Source k) : Prop :=
  (∀ s i, (LatticeCrypto.centeredRepr (H s i)).natAbs ≤ 2^cutoff k) ∧
  ∀ s i, (LatticeCrypto.centeredRepr (H s i - inputPhase (Y s) s i)).natAbs ≤ 2^exponent k h

noncomputable def error (k h : ℕ) := expense k h +
  Recycle.cost ((cubic k).choose 2) (count k) (Fintype.card (Vec (modulus k) (cubic k)))

theorem negligible_error {h : ℕ → ℕ} (hh : Slack h) :
    negligible (fun k ↦ ENNReal.ofReal (error k (h k))) := by
  refine negligible_ofReal_add (negligible_expense hh) (Core.hash_negligible enough _ ?_)
  intro k
  simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _)

theorem distance {k h : ℕ} (hk : 7 ≤ k) (hh : h ≤ scale k)
    {H : Signal k} {Y : Bits (cubic k) → Source k} (hH : Fits k h H Y) :
    tvDist (source H (narrow k) >>= generate
        (Core.compiler (left k) (cutoff k) (native k) (publicSamples k)) (wideRadius k) (retries k))
      (reference (native k) (publicSamples k) (left k) (cutoff k) (wideRadius k) (retries k) Y) ≤
        error k h :=
  transport _ _ _ _ _ _ _ _ _ _ (narrowPrecision k) (2^exponent k h) (allowance k h)
    (amplify k h hk hh) (narrow_support_bound k) hH.1 hH.2 le_rfl

theorem affine {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) {h : ℕ → ℕ} (hh : Slack h)
    (H : ∀ k, Signal k) (hH : ∀ᶠ k in Filter.atTop, ∃ Z, Fits k (h k) (H k) (fun _ ↦ Z)) :
    negligible (fun k ↦ ENNReal.ofReal (measured k (D k) (source (H k) (narrow k)))) := by
  obtain ⟨ε,hε,hc⟩ := uniform_menu P 1 hl
  have hn := negligible_ofReal_add (negligible_error hh) hε
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [Filter.eventually_ge_atTop 7,hh.1,hH] with k hk hs hz
  obtain ⟨Z,hz⟩ := hz
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < count k := by unfold count errorCount publicSamples; omega
  have hp : 1 ≤ 2 * (count k:ℝ) := by
    have : 1 ≤ (count k:ℝ) := by exact_mod_cast hm
    linarith
  have hn' : 0 ≤ measured k (D k) (source (H k) (narrow k)) := abs_nonneg _
  refine (le_mul_of_one_le_left hn' hp).trans ?_
  apply Near.bound _ _ _ _ _ _ _ Z _ _ hm (distance hk hs hz)
  intro x u
  exact hc k _ (hd k) (left k) (fun _ ↦ x) (fun _ ↦ u) (fun _ ↦ ⟨0,by simp⟩)

theorem magnitude (k w : ℕ) (s : Bits (cubic k)) (i : Triangle.Index (cubic k)) :
    (LatticeCrypto.centeredRepr (Triangle.signal (q := modulus k) w s i)).natAbs ≤ 2^w := by
  unfold Triangle.signal
  split
  · rw [LatticeCrypto.centeredRepr_natAbs_neg]
    simpa using centeredRepr_natCast_natAbs_le (q := modulus k) (2 ^ w)
  simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le (2^w))

theorem quadratic {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) {h : ℕ → ℕ} (hh : Slack h)
    (w : ℕ → ℕ) (hw : ∀ᶠ k in Filter.atTop, w k ≤ exponent k (h k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (measured k (D k) (Triangle.source (w k) (narrow k) (cubic k)))) := by
  refine affine hl D hd hh (fun k ↦ Triangle.signal (w k)) ?_
  filter_upwards [hw] with k hk
  have he := fun s i ↦ (magnitude k (w k) s i).trans (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨0,fun s i ↦ (he s i).trans
    (Nat.pow_le_pow_right (by decide) (by unfold exponent cutoff; omega)),fun s i ↦ ?_⟩
  simpa [inputPhase] using he s i

def reserve (k : ℕ) := reach (logWidth k)

theorem reserve_slack : Slack reserve := by
  refine ⟨?_,log_decay⟩
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.1
    (eventually_polynomial_lt ((Polynomial.X + 1)^2))
  filter_upwards [Filter.eventually_ge_atTop (2^m)] with k hk
  have ht := hm (Nat.log 2 (k+1)) (Nat.le_log_of_pow_le (by decide) (by omega))
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] at ht
  refine le_trans ?_ (ht.le.trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)))
  rw [reserve,reach,sq]
  exact Nat.mul_le_mul_left _ (Nat.log_le_self _ _)

def genuineSignal (k : ℕ) : Signal k := Triangle.signal (cutoff k)

def center (k : ℕ) (s : Bits (cubic k)) : Source k := (0,genuineSignal k s)

theorem centered (k h : ℕ) : Fits k h (genuineSignal k) (center k) := by
  refine ⟨magnitude k _,fun s i ↦ ?_⟩
  simpa [center,inputPhase] using
    (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le (2^exponent k h))

theorem stability (D : ∀ k, ViewObserver k) {h : ℕ → ℕ} (hh : Slack h)
    (H : ∀ k, Signal k) (hH : ∀ᶠ k in Filter.atTop, Fits k (h k) (H k) (center k)) :
    negligible (fun k ↦ ENNReal.ofReal
      |measured k (D k) (source (H k) (narrow k)) - challenge k (D k)|) := by
  have he := negligible_error hh
  have hv := Core.hash_negligible enough
    (fun k ↦ Fintype.card (Vec (modulus k) (cubic k))) (by
      intro k
      simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _))
  have hn := negligible_ofReal_add he (negligible_ofReal_add he
    (negligible_ofReal_add (Core.flood_negligible Block.fits) hv))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [Filter.eventually_ge_atTop 7,hh.1,hH] with k hk hs hz
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < count k := by unfold count errorCount publicSamples; omega
  have hp : 1 ≤ 2 * (count k:ℝ) := by
    have : 1 ≤ (count k:ℝ) := by exact_mod_cast hm
    linarith
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _) hp) ?_
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * (count k:ℝ)),← abs_mul,mul_sub]
  apply endpoints _ _ _ _ _ _ _ _ _ hm (separated k)
  have hr := distance hk hs (centered k (h k))
  rw [tvDist_comm] at hr
  unfold tvDist
  refine (tvDist_triangle _ _ _).trans (add_le_add (distance hk hs hz) ?_)
  refine (tvDist_triangle _ _ _).trans (add_le_add hr ?_)
  exact Core.distance (left k) (cutoff k) (native k) (publicSamples k)
    (narrow k) (wideRadius k) (retries k) (tolerance k) (narrowPrecision k) rfl
    (Product.scale_bound k (by omega)) (narrow_support_bound k)
    (SingleScale.tolerance_bound k hk)

theorem circular_iff {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (H : ∀ k, Signal k) (hH : ∀ᶠ k in Filter.atTop, Fits k (reserve k) (H k) (center k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (measured k (D k) (source (H k) (narrow k)))) := by
  rw [Separate.circular_iff hl D hd]
  have h := stability D reserve_slack H hH
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add h ht)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))

theorem lower_range {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal (measured k (D k)
      (Triangle.source (exponent k (reserve k)) (narrow k) (cubic k)))) :=
  quadratic hl D hd reserve_slack _ (Filter.Eventually.of_forall fun _ ↦ le_rfl)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin
