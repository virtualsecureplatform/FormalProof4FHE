import FormalProof4FHE.LWE.GSWOneCircularSwitchCode

/-! # Uniform approximation on reflected keys and parity classes of the restricted spectrum -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Mixed.Code.Band
open GSWSampling Restriction Prediction Extrapolate Interaction Layers.Paired
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n m d k : ℕ}

def allowed (k : ℕ) (z : Flags (dimension k)) : Prop :=
  reach (k+1) < (owners z).card ∧ (owners z).card ≤ ceiling (k+1) ∧
    Internal.hasMatching (k+1) (edgesOf z)

variable (D : ViewObserver k)

noncomputable def filtered (z : Flags (dimension k)) :=
  spectrum D z * Ball.weightAt (k+1) (owners z).card

theorem support (z : Flags (dimension k)) (h : ¬ allowed k z) : filtered D z = 0 := by
  by_cases hl : (owners z).card ≤ reach (k+1)
  · rw [filtered,Ball.weight_zero hl,mul_zero]
  by_cases hu : (owners z).card ≤ ceiling (k+1)
  · have hz : Averaged.factorMean k z = 0 := by
      by_contra hn
      exact h ⟨lt_of_not_ge hl,hu,nonzero z hn⟩
    simp [filtered,spectrum,Averaged.applyMean,hz]
  simp [filtered,spectrum,Averaged.applyMean,Active.upper D z (lt_of_not_ge hu)]

def translate (a : Flags n) (F : Flags n → ℝ) (w : Flags n) := F (Parity.combine a w)

theorem evaluation (a : Flags (dimension k)) :
    transform (filtered D) a =
      Owners.weighted (lower _) (translate a (transform (spectrum D))) Parity.emptyBits (k+1) := by
  unfold transform Owners.weighted
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change _ = if reach (k+1) < (owners z).card then
    coefficient (fun w ↦ transform (spectrum D) (Parity.combine a w)) z *
      Ball.weightAt (k+1) (owners z).card else 0
  rw [shifted_coefficient,Combined.inverse,filtered,mul_assoc]
  split
  · rfl
  next h => rw [Ball.weight_zero (le_of_not_gt h),mul_zero,mul_zero]

theorem spectrum_close {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k ≥ 1, ∀ a, |edgeGap k (L k) a - transform (spectrum (L k)) a| ≤ b k := by
  obtain ⟨b,hb,h⟩ := Averaged.uniform hl L hd 1
  have hn : negligible (fun k ↦ ENNReal.ofReal
      (((2*(k+1)+1 : ℕ) : ℝ)^2 * budget k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul Active.small
      ((2*(Polynomial.X+1)+1)^2))
    intro k
    rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_pow]
  refine ⟨_,negligible_ofReal_add hb hn,?_⟩
  intro k hk a
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (difference hk _ _))
  have hx := h k Parity.emptyBits a
  rw [Averaged.transformed] at hx
  rw [scaled_eq]
  have he : Parity.walsh a Parity.emptyBits = 1 := by
    simp [Parity.walsh,Parity.bitSign,Parity.emptyBits]
  simpa only [he,Int.cast_one,one_mul] using hx

theorem uniform {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P) :
    ∃ b : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (b k)) ∧
      ∀ k ≥ 1, ∀ a, |edgeGap k (L k) a - transform (filtered (L k)) a| ≤ b k := by
  obtain ⟨ε,hε,h⟩ := Owners.cutoff_at P hl
  obtain ⟨b,hb,hbnd⟩ := spectrum_close hl L hd
  have hn : negligible (fun k ↦ ENNReal.ofReal ((1 + ((k+1 : ℕ) : ℝ)^8) * b k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul hb (1+(Polynomial.X+1)^8))
    intro k
    rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    exact le_rfl
  refine ⟨_,negligible_ofReal_add hε hn,?_⟩
  intro k hk a
  rw [evaluation]
  refine (abs_sub_le _ _ _).trans (add_le_add (h k hk _ (hd k) (lower _) Parity.emptyBits a) ?_)
  rw [subtract]
  exact Combined.stable _ _ _ (by omega) ((abs_nonneg _).trans (hbnd k hk a))
    (fun w ↦ hbnd k hk (Parity.combine a w))

theorem mass_stable (C : Family m n d) (E : Flags n) (x : Bits m)
    (F G : Flags n → ℝ) {b : ℝ} (h : ∀ a, |F a - G a| ≤ b) :
    |mass C E F x - mass C E G x| ≤ b := by
  rw [mass,mass,← grouping,← grouping,coefficient,coefficient,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_)
  rw [← mul_sub,abs_mul]
  rcases Parity.unit x t with ht|ht <;> simpa [ht] using h (flags E (C.word t))

open scoped Classical in
noncomputable def selected (C : Family m (dimension k) (cubic k))
    (E : Flags (dimension k)) (x : Bits m) :=
  Finset.univ.filter (fun z ↦ allowed k z ∧ agrees C E z x)

theorem class_eq (C : Family m (dimension k) (cubic k)) (E : Flags (dimension k)) (x : Bits m) :
    mass C E (transform (filtered D)) x = ∑ z ∈ selected C E x, filtered D z := by
  classical
  simp only [mass,selected,Finset.sum_filter,Combined.inverse]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : allowed k z
  · simp [h]
  · simp [h,support D z h]

theorem approximation {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    {r : ℕ → ℕ} (A : ∀ k, Family (r k) (dimension k) (cubic k))
    (N : Polynomial ℕ) (hn : ∀ k, 2^(r k) ≤ N.eval k)
    (x : ∀ k, Flags (dimension k) → Bits (r k)) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 E,
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        (2:ℝ)^(r k) * abs (∑ z ∈ selected (A k) E (x k E), filtered (D k) z)|)) := by
  obtain ⟨b,hb,h⟩ := uniform hl D hd
  refine negligible_of_eventuallyLE ?_ (negligible_add (Code.approximation hl D hd A N hn x)
    (negligible_polynomial_mul hb N))
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Flags (dimension k))))
    Finset.univ_nonempty (((N.eval k : ℕ) : ℝ) * b k),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun E _ ↦ ?_
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [← class_eq,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(r k))]
  exact mul_le_mul (by exact_mod_cast hn k) ((abs_abs_sub_abs_le _ _).trans
    (mass_stable _ _ _ _ _ (h k hk))) (abs_nonneg _) (Nat.cast_nonneg _)

noncomputable def price (S : Finset (Flags (dimension k))) :=
  ∑ z ∈ S, (Averaged.factorMean k z * Ball.weightAt (k+1) (owners z).card)^2 /
    (2:ℝ)^(owners z).card

theorem cost_bound (S : Finset (Flags (dimension k))) :
    (∑ z ∈ S, filtered D z)^2 ≤ Energy.total D * price S := by
  simpa only [filtered,spectrum,Averaged.applyMean,mul_assoc,price] using
    Energy.test_bound D S (fun z ↦ Averaged.factorMean k z * Ball.weightAt (k+1) (owners z).card)

theorem expected_cost (S : Flags (dimension k) → Finset (Flags (dimension k))) :
    (𝔼 E, |∑ z ∈ S E, filtered D z|)^2 ≤ Energy.total D * (𝔼 E, price (S E)) := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun E ↦ |∑ z ∈ S E, filtered D z|) (fun _ ↦ (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,Finset.expect_const,Finset.univ_nonempty] at h
  rw [Finset.mul_expect]
  exact h.trans (Finset.expect_le_expect fun E _ ↦ cost_bound D (S E))

theorem small_sum {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    (S : ∀ k, Flags (dimension k) → Finset (Flags (dimension k)))
    (Q : Polynomial ℕ) (hq : ∀ k, (𝔼 E, price (S k E)) ≤ ((Q.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 E, |∑ z ∈ S k E, filtered (L k) z|)) := by
  apply SearchFiber.decay_of_square _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
  refine negligible_of_le ?_ (negligible_polynomial_mul (Energy.negligible_total hl L hd) Q)
  intro k
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_comm _ (Energy.total _)]
  exact ENNReal.ofReal_le_ofReal ((expected_cost _ _).trans
    (mul_le_mul_of_nonneg_left (hq k) (by unfold Energy.total; positivity)))

theorem prune {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    {r : ℕ → ℕ} (A : ∀ k, Family (r k) (dimension k) (cubic k))
    (N : Polynomial ℕ) (hn : ∀ k, 2^(r k) ≤ N.eval k)
    (x : ∀ k, Flags (dimension k) → Bits (r k))
    (S : ∀ k, Flags (dimension k) → Finset (Flags (dimension k)))
    (hs : ∀ k E, S k E ⊆ selected (A k) E (x k E))
    (Q : Polynomial ℕ) (hq : ∀ k, (𝔼 E, price (S k E)) ≤ ((Q.eval k : ℕ) : ℝ)) :
    negligible (fun k ↦ ENNReal.ofReal (𝔼 E,
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k) -
        (2:ℝ)^(r k) * abs (∑ z ∈ selected (A k) E (x k E) \ S k E, filtered (L k) z)|)) := by
  refine negligible_of_le ?_ (negligible_add (approximation hl L hd A N hn x)
    (negligible_polynomial_mul (small_sum hl L hd S Q hq) N))
  intro k
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun E _ ↦ ?_
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(r k))]
  refine mul_le_mul (by exact_mod_cast hn k) ((abs_abs_sub_abs_le _ _).trans ?_)
    (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← Finset.sum_sdiff (hs k E),add_sub_cancel_left]

theorem security_of_cover {P : Polynomial ℕ} (hl : Hard cubic)
    (L : ∀ k, ViewObserver k) (hd : Small L P)
    {r : ℕ → ℕ} (A : ∀ k, Family (r k) (dimension k) (cubic k))
    (N : Polynomial ℕ) (hn : ∀ k, 2^(r k) ≤ N.eval k)
    (x : ∀ k, Flags (dimension k) → Bits (r k))
    (S : ∀ k, Flags (dimension k) → Finset (Flags (dimension k)))
    (hs : ∀ k E, S k E ⊆ selected (A k) E (x k E))
    (Q : Polynomial ℕ) (hq : ∀ k, (𝔼 E, price (S k E)) ≤ ((Q.eval k : ℕ) : ℝ))
    (hc : ∀ k E z, z ∈ selected (A k) E (x k E) → filtered (L k) z ≠ 0 → z ∈ S k E) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k))) := by
  refine negligible_of_le ?_ (prune hl L hd A N hn x S hs Q hq)
  intro k
  have he (E : Flags (dimension k)) :
      (∑ z ∈ selected (A k) E (x k E) \ S k E, filtered (L k) z) = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    obtain ⟨hi,ho⟩ := Finset.mem_sdiff.mp hz
    exact not_ne_iff.mp (fun h ↦ ho (hc k E z hi h))
  simp only [he,abs_zero,mul_zero,sub_zero,Finset.expect_const,Finset.univ_nonempty]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Owners.Combined.Active.Energy.Mixed.Code.Band
