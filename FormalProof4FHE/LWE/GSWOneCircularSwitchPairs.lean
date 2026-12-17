import FormalProof4FHE.LWE.GSWOneCircularSwitchTagged

/-! # Autocorrelation after averaging the signed response -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Pairs
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction Ball Ball.Many

variable {n h q d m t : ℕ} [NeZero q]

noncomputable def synth (A : Bits n → ℝ) (x : Bits n) :=
  ∑ z, (Parity.walsh z x : ℝ) * A z

theorem extract (A : Bits n → ℝ) (z : Bits n) : coefficient (synth A) z = A z := by
  have ho (w : Bits n) : (𝔼 x, (Parity.walsh z x : ℝ) * Parity.walsh w x) =
      if w = z then 1 else 0 := by
    have hw (a x : Bits n) : Parity.walsh a x = Parity.walsh x a := by
      simp [Parity.walsh,Bool.and_comm]
    simp only [hw z,hw w,Fintype.expect_eq_sum_div_card,SearchFiber.orthogonal,@eq_comm _ z w]
    split <;> simp
  unfold coefficient synth
  simp only [Finset.mul_sum,← mul_assoc,Finset.expect_sum_comm,← Finset.expect_mul,ho]
  simp

noncomputable def corr (A : Bits n → ℝ) (v : Bits n) :=
  ∑ z, A z * A (Parity.combine z v)

theorem square (A : Bits n → ℝ) (x : Bits n) :
    synth (corr A) x = (synth A x)^2 := by
  rw [sq]
  unfold synth corr
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hw (v : Bits n) : Parity.walsh v x = Parity.walsh x v := by
    simp [Parity.walsh,Bool.and_comm]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  refine Fintype.sum_equiv (Parity.flipBy z) _ _ fun v ↦ ?_
  simp only [Parity.flipBy,Equiv.coe_fn_mk,hw,Hadamard.product,Int.cast_mul]
  rcases Parity.unit x z with he|he <;> rw [he] <;> norm_num <;> ring

noncomputable def band (t : ℕ) (A : Bits n → ℝ) :=
  ∑ v ∈ Finset.univ.filter (fun v : Bits n ↦
    reach t < countOnes v ∧ reach t < n - countOnes v),
    corr A v * weightAt t (countOnes v) * weightAt t (n - countOnes v)

theorem band_eq (A : Bits n → ℝ) :
    band t A = 4 * Ball.Many.residual t (fun x ↦ (synth A x)^2 / 4)
      [Ball.Many.ones n,Parity.emptyBits] := by
  have he (v : Bits n) : coefficient (fun x ↦ (synth A x)^2 / 4) v = corr A v / 4 := by
    rw [← extract (corr A) v]
    simp only [coefficient,square,mul_div_assoc',Finset.expect_div]
  rw [← middle_eq,band,middle,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [he]
  ring

theorem diagonal (A : Bits n → ℝ) :
    (∑ z, (A z)^2) = 𝔼 x, (synth A x)^2 := by
  have h : coefficient (synth (corr A)) Parity.emptyBits = corr A Parity.emptyBits :=
    extract _ _
  have hz (z : Bits n) : Parity.combine z Parity.emptyBits = z := by
    funext i; simp [Parity.combine,Parity.emptyBits]
  have hw (x : Bits n) : Parity.walsh Parity.emptyBits x = 1 := by
    simp [Parity.emptyBits,Parity.walsh,Parity.bitSign]
  simp only [coefficient,square,hw,Int.cast_one,one_mul,corr,hz,← sq] at h
  exact h.symm

variable (C : Family n h m) (G : Bits n → Bits n → ℝ) (Y : Bits n → List (Bits n))

noncomputable def spectrum (t : ℕ) (z : Bits n) :=
  Tagged.multiplier C z * 𝔼 s, mode (G s) (Y s) t z

theorem synthesis (x : Bits n) :
    synth (spectrum C G Y t) x = 𝔼 s, Tagged.project C (moved (G s) x) (Y s) t := by
  classical
  simp only [synth,spectrum,Tagged.project,Tagged.multiplier,Finset.sum_filter,
    Finset.mul_expect,← Finset.expect_sum_comm,moved_mode]
  refine Finset.expect_congr rfl fun s _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  split <;> ring

theorem closed {α : Type} [Fintype α] [Nonempty α] (F : α → Bits n → ℝ) {b : ℝ}
    (hf : ∀ i, smallOn d b (F i)) : smallOn d b (fun x ↦ 𝔼 i, F i x) := by
  intro e c
  refine le_trans (Finset.expect_le_expect fun x _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun i _ ↦ hf i e c

variable [NeZero m]

noncomputable def plain (x : Bits n) := 𝔼 s, 𝔼 i, 𝔼 u, moved (G s) (offsetAt C i u) x

theorem plain_small {b : ℝ} (hs : ∀ s, smallOn d b (G s)) :
    smallOn d b (plain C G) := by
  exact closed _ fun s ↦ closed _ fun _ ↦ closed _ fun _ ↦ Flux.shift (hs s) _

theorem plain_bound (hp : ∀ s x, |G s x| ≤ 1) (x : Bits n) : |plain C G x| ≤ 1 := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hp s _)

theorem uniform (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ s x, |G s x| ≤ 1) (hs : ∀ s, smallOn d b (G s))
    {l : ℕ} (hl : ∀ s, (Y s).length ≤ l) (x : Bits n) :
    |plain C G x - synth (spectrum C G Y t) x| ≤ error t d l b := by
  rw [synthesis,plain,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  rw [Tagged.projection,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_)
  have he : moved (G s) (offsetAt C i u) x =
      moved (moved (G s) x) (offsetAt C i u) Parity.emptyBits := by
    unfold moved
    congr 1
    funext j
    simp [Parity.combine,Parity.emptyBits,Bool.xor_comm]
  rw [he]
  refine (Ball.Many.reduction ht hn hb (moved (moved (G s) x) (offsetAt C i u)) (fun _ ↦ hp s _)
    (Flux.shift (Flux.shift (hs s) x) (offsetAt C i u)) (Y s)).trans ?_
  unfold error
  gcongr
  · simp
  exact hl s

omit [NeZero m] in
theorem square_small (A : Bits n → ℝ) {b δ : ℝ} (hs : smallOn d b (plain C G))
    (hp : ∀ x, |plain C G x| ≤ 1)
    (he : ∀ x, |plain C G x - synth A x| ≤ δ) (hd : δ ≤ 1) :
    (∀ x, |(synth A x)^2 / 4| ≤ 1) ∧
    smallOn d (b + δ) (fun x ↦ (synth A x)^2 / 4) := by
  have hu (x : Bits n) : |synth A x| ≤ |plain C G x| + δ := by
    have h := he x
    rw [abs_sub_comm] at h
    linarith [(abs_sub_abs_le_abs_sub _ _).trans h]
  have hv (x : Bits n) : |synth A x| ≤ 2 := by linarith [hu x,hp x]
  have hw (x : Bits n) : |(synth A x)^2 / 4| ≤ |synth A x| / 2 := by
    rw [abs_of_nonneg (by positivity),← sq_abs]
    nlinarith [hv x,abs_nonneg (synth A x)]
  constructor
  · intro x
    linarith [hv x,hw x]
  intro e c
  refine le_trans (b := 𝔼 s, (|plain C G (join e Bool (s,c))| + δ))
    (Finset.expect_le_expect fun s _ ↦ ?_) ?_
  · exact le_trans (le_trans (hw _) (half_le_self (abs_nonneg _))) (hu _)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add (hs e c) le_rfl

theorem estimates (ht : 2 ≤ t) (hn : n = t^2*(2*d)) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ s x, |G s x| ≤ 1) (hs : ∀ s, smallOn d b (G s))
    {l : ℕ} (hl : ∀ s, (Y s).length ≤ l) (hd : error t d l b ≤ 1) :
    let A := spectrum C G Y t
    (∑ z, (A z)^2) ≤ 4 * (b + error t d l b) ∧
      |(synth A Parity.emptyBits)^2 - band t A| ≤
        4 * error t d 2 (b + error t d l b) := by
  intro A
  obtain ⟨hv,hw⟩ := square_small C G A (plain_small C G hs) (plain_bound C G hp)
    (uniform C G Y ht hn hb hp hs hl) hd
  have h0 : 0 ≤ error t d l b := mul_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by simp))) (by positivity)
  constructor
  · let e := Prefix.splitAt (show d ≤ n by
      have h : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
      nlinarith)
    rw [diagonal,exterior_mean e]
    refine Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw e c) (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ ↦ ?_
    rw [abs_of_nonneg (by positivity)]
    linarith
  have he := Ball.Many.reduction ht hn (add_nonneg hb h0) _ hv hw [Ball.Many.ones n,Parity.emptyBits]
  rw [band_eq,show (synth A Parity.emptyBits)^2 = 4 * ((synth A Parity.emptyBits)^2 / 4) by ring,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

def allowed (t : ℕ) (z : Bits n) :=
  dual C.toLabels z ∧ 2 * oddCount C z ≠ m ∧
    ∃ s, ∀ y ∈ Y s, reach t < (diffSet y z).card

omit [NeZero m] in
theorem vanish (z : Bits n) (hz : ¬ allowed C Y t z) : spectrum C G Y t z = 0 := by
  classical
  unfold spectrum Tagged.multiplier
  by_cases hd : dual C.toLabels z
  · rw [ite_eq_left hd]
    by_cases hh : 2 * oddCount C z = m
    · have he : 2 * (oddCount C z:ℝ) = m := by exact_mod_cast hh
      rw [factor_eq,he,sub_self,zero_div,zero_mul]
    have he (s : Bits n) : mode (G s) (Y s) t z = 0 := by
      have hs : ¬ ∀ y ∈ Y s, reach t < (diffSet y z).card :=
        fun h ↦ hz ⟨hd,hh,s,h⟩
      push Not at hs
      exact Ball.Many.outside _ _ _ hs
    simp [he]
  rw [ite_eq_right hd,zero_mul]

open scoped Classical in
omit [NeZero m] in
theorem pairs (v : Bits n) :
    corr (spectrum C G Y t) v =
      ∑ z ∈ Finset.univ.filter (fun z ↦ (allowed C Y t z ∧
        allowed C Y t (Parity.combine z v))),
        spectrum C G Y t z * spectrum C G Y t (Parity.combine z v) := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hn
  by_cases ha : allowed C Y t z
  · have hb : ¬ allowed C Y t (Parity.combine z v) := fun h ↦
      hn (Finset.mem_filter.mpr ⟨hz,by simp [ha,h]⟩)
    rw [vanish C G Y _ hb,mul_zero]
  rw [vanish C G Y _ ha,zero_mul]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {P : Polynomial ℕ} (D : ∀ k, ViewObserver k)
  (Y : ∀ k, Bits (dimension k) → List (Bits (dimension k)))
  {H J : ℕ → ℕ} [∀ k, NeZero (J k)]
  (L : ∀ k, Family (dimension k) (H k) (J k))

noncomputable def terms (k : ℕ) :=
  spectrum (L k) (Tagged.model (L k) (native k) (publicSamples k)
    (wideRadius k) (retries k) (D k)) (Y k) (k+1)

omit [∀ k, NeZero (J k)] in
theorem zero (k : ℕ) :
    |synth (terms D Y L k) Parity.emptyBits| = Tagged.target D Y L k := by
  have he (F : Bits (dimension k) → ℝ) : moved F Parity.emptyBits = F := by
    funext x
    have hx : Parity.combine Parity.emptyBits x = x := by funext i; simp [Parity.combine,Parity.emptyBits]
    simp [moved,hx]
  simp only [terms,synthesis,he,Tagged.target,Tagged.reduced]

theorem decay {b : ℕ → ℝ} (hb : negligible (fun k ↦ ENNReal.ofReal (b k)))
    (l : ℕ) : negligible (fun k ↦ ENNReal.ofReal (error (k+1) (cubic k) l (b k))) := by
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  have ha : negligible (fun k ↦ ENNReal.ofReal (max (b k) 0)) := by
    simpa [ENNReal.ofReal_max] using hb
  refine negligible_of_le ?_ (negligible_polynomial_mul
    (negligible_ofReal_add ha hsmall) ((1+(Polynomial.X+1)^8)^l))
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp only [error,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  have ha' : 0 ≤ max (b k) 0 := le_max_right _ _
  have hp : 1 ≤ 1 + ((k:ℝ)+1)^8 := by simp; positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) le_rfl)
    (sub_nonneg.mpr (one_le_pow₀ hp))).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))

theorem four {b : ℕ → ℝ} (hb : negligible (fun k ↦ ENNReal.ofReal (b k))) :
    negligible (fun k ↦ ENNReal.ofReal (4 * b k)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hb 4)
  intro k
  rw [Polynomial.eval_ofNat,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  norm_num

noncomputable def mass (k : ℕ) := ∑ z, (terms D Y L k z)^2

noncomputable def discrepancy (k : ℕ) :=
  |(Tagged.target D Y L k)^2 - band (k+1) (terms D Y L k)|

theorem quantitative (hl : Hard cubic) (hd : Small D P)
    (l : ℕ) (hm : ∀ k s, (Y k s).length ≤ l) :
    negligible (fun k ↦ ENNReal.ofReal (mass D Y L k)) ∧
    negligible (fun k ↦ ENNReal.ofReal (discrepancy D Y L k)) := by
  obtain ⟨b,hb,hu⟩ := uniform_menu P 1 hl
  let δ := fun k ↦ error (k+1) (cubic k) l (b k)
  have hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)) := decay hb l
  have hz := hδ 0
  simp only [pow_zero,one_mul] at hz
  have h1 : ∀ᶠ k in Filter.atTop, δ k ≤ 1 := by
    filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by norm_num))] with k hk
    exact ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1) |>.mp
      (by simpa using hk.le)
  have hest : ∀ᶠ k in Filter.atTop,
      mass D Y L k ≤ 4 * (b k + δ k) ∧
      discrepancy D Y L k ≤ 4 * error (k+1) (cubic k) 2 (b k + δ k) := by
    filter_upwards [Filter.eventually_ge_atTop 1,h1] with k hk hk'
    have hc : ∀ e : LayoutAt cubic k,
        Controlled (native k) (publicSamples k) e (fresh k) (D k) (b k) := by
      intro e a t
      exact hu k _ (hd k) e (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)
    have hb0 := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
      (hc (Prefix.splitAt (Block.fits k)) 0 0)
    rw [discrepancy,← zero,sq_abs]
    refine estimates (L k) (Tagged.model (L k) (native k) (publicSamples k)
      (wideRadius k) (retries k) (D k)) (Y k) (t := k+1) (by omega)
      (full_span k) hb0 ?_ ?_ (hm k) hk'
    · intro s x
      have hp (X : ProbComp Bool) : (Pr[= true | X]).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
      unfold Tagged.model moved affine response complete score
      rw [abs_sub_le_iff]
      exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
        (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩
    intro s
    apply Flux.shift
    intro e c
    simp_rw [Edges.restrict]
    exact exterior_bound _ _ _ _ _ (hc e) _ _
  have he := negligible_ofReal_add hb hδ
  constructor
  · refine negligible_of_eventuallyLE ?_ (four he)
    exact hest.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.1
  refine negligible_of_eventuallyLE ?_ (four (decay he 2))
  exact hest.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h.2

noncomputable def target (k : ℕ) := |band (k+1) (terms D Y L k)|

theorem circular_iff (hl : Hard cubic) (hd : Small D P)
    (l : ℕ) (hm : ∀ k s, (Y k s).length ≤ l) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D Y L k)) := by
  rw [Tagged.circular_iff D Y L hl hd l hm]
  have he := (quantitative D Y L hl hd l hm).2
  constructor
  · intro ht
    have hs : negligible (fun k ↦ ENNReal.ofReal ((Tagged.target D Y L k)^2)) := by
      have hz := ht 0
      simp only [pow_zero,one_mul] at hz
      refine negligible_of_eventuallyLE ?_ ht
      filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by norm_num))] with k hk
      apply ENNReal.ofReal_le_ofReal
      rw [sq]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp (by simpa using hk.le))
    refine negligible_of_le ?_ (negligible_ofReal_add he hs)
    intro k
    apply ENNReal.ofReal_le_ofReal
    unfold target discrepancy
    rw [abs_sub_comm]
    linarith [abs_sub_abs_le_abs_sub (band (k+1) (terms D Y L k))
      ((Tagged.target D Y L k)^2),abs_of_nonneg (sq_nonneg (Tagged.target D Y L k))]
  intro ht
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) ?_
  refine negligible_of_le ?_ (negligible_ofReal_add he ht)
  intro k
  apply ENNReal.ofReal_le_ofReal
  unfold discrepancy target
  exact sub_le_iff_le_add.mp (le_trans (sub_le_sub_left (le_abs_self _) _) (le_abs_self _))

noncomputable def row (t : ℕ) (A : Bits n → ℝ) (z : Bits n) :=
  ∑ v ∈ Finset.univ.filter (fun v : Bits n ↦
    reach t < countOnes v ∧ reach t < n - countOnes v),
    A (Parity.combine z v) * weightAt t (countOnes v) * weightAt t (n - countOnes v)

theorem row_sum (A : Bits n → ℝ) : band t A = ∑ z, A z * row t A z := by
  simp only [band,corr,row,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

noncomputable def keep (t : ℕ) (A : Bits n → ℝ) (z : Bits n) :=
  |A z| < Real.sqrt (∑ u, (A u)^2) * |row t A z|

open scoped Classical in
noncomputable def retainedSum (t : ℕ) (A : Bits n → ℝ) :=
  ∑ z ∈ Finset.univ.filter (keep t A), A z * row t A z

theorem discard (A : Bits n → ℝ) :
    |band t A - retainedSum t A| ≤ Real.sqrt (∑ z, (A z)^2) := by
  classical
  let B := Real.sqrt (∑ z, (A z)^2)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have he : B^2 = ∑ z, (A z)^2 := Real.sq_sqrt (by positivity)
  rw [row_sum,retainedSum,Finset.sum_filter,← Finset.sum_sub_distrib]
  rcases hb.eq_or_lt with h | h
  · have hz : ∀ z, A z = 0 := by
      intro z
      have hu := Finset.single_le_sum (f := fun x ↦ (A x)^2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ z)
      rw [← he,← h] at hu
      nlinarith
    simp [hz]
  apply le_of_mul_le_mul_left _ h
  rw [show Real.sqrt (∑ z, (A z)^2) = B from rfl,← sq,he]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hb).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split
  · simp [sq_nonneg]
  next hz =>
    have hh : B * |row t A z| ≤ |A z| := le_of_not_gt hz
    rw [sub_zero,abs_mul,mul_left_comm,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

noncomputable def tail (k : ℕ) := |retainedSum (k+1) (terms D Y L k)|

theorem tail_iff (hl : Hard cubic) (hd : Small D P)
    (l : ℕ) (hm : ∀ k s, (Y k s).length ≤ l) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (tail D Y L k)) := by
  rw [circular_iff D Y L hl hd l hm]
  have hm' : negligible (fun k ↦ ENNReal.ofReal (Real.sqrt (mass D Y L k))) := by
    apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    have he (k : ℕ) : 0 ≤ mass D Y L k := by unfold mass; positivity
    simp_rw [Real.sq_sqrt (he _)]
    exact (quantitative D Y L hl hd l hm).1
  have he (k : ℕ) : |target D Y L k - tail D Y L k| ≤ Real.sqrt (mass D Y L k) :=
    (abs_abs_sub_abs_le _ _).trans (discard _)
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add hm' ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (he k)).1]
  intro ht
  refine negligible_of_le ?_ (negligible_ofReal_add hm' ht)
  intro k
  apply ENNReal.ofReal_le_ofReal
  linarith [(abs_le.mp (he k)).2]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Pairs
